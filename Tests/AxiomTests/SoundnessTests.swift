import XCTest
@testable import Axiom

/// Kernel soundness probes: accept only well-typed CIC terms, and reject the classic
/// unsound patterns. Accepting any REJECT case is a red flag.
final class SoundnessTests: XCTestCase {

    private var nat: Term { .variable("Nat") }

    private func natEnvironment() throws -> DeclarationEnvironment {
        var env = DeclarationEnvironment()
        try env.add(Declaration(name: "Nat", kind: .inductive, type: .universe(0)))
        try env.add(Declaration(name: "zero", kind: .constructor, type: nat))
        try env.add(
            Declaration(
                name: "succ",
                kind: .constructor,
                type: .pi(param: "n", type: nat, body: nat)
            )
        )
        try env.closeInductive("Nat")
        return env
    }

    // MARK: - Universes (ACCEPT / REJECT)

    func testUniverseZeroInhabitsUniverseOne() throws {
        let inferred = try TypeChecker.typeCheck(term: .universe(0))
        XCTAssertEqual(inferred, .universe(1))
    }

    func testUniverseIsNotAnElementOfItself() {
        var checker = TypeChecker()
        XCTAssertThrowsError(
            try checker.checkTermMatchesType(.universe(0), expected: .universe(0))
        ) { error in
            guard case .typeMismatch(let expected, let actual) = error as? TypeError else {
                return XCTFail("Expected typeMismatch, got \(error)")
            }
            XCTAssertEqual(expected, .universe(0))
            XCTAssertEqual(actual, .universe(1))
        }
    }

    func testUniverseOneIsNotUniverseZero() {
        var checker = TypeChecker()
        XCTAssertThrowsError(
            try checker.checkTermMatchesType(.universe(1), expected: .universe(0))
        ) { error in
            guard case .typeMismatch = error as? TypeError else {
                return XCTFail("Expected typeMismatch, got \(error)")
            }
        }
    }

    func testPropInhabitsTypeOne() throws {
        XCTAssertEqual(try TypeChecker.typeCheck(term: .prop), .universe(1))
        XCTAssertFalse(try Conversion().areDefinitionallyEqual(.prop, .universe(0)))
        XCTAssertFalse(try Conversion().areDefinitionallyEqual(.prop, .universe(1)))
    }

    func testPropIsAcceptedAtTypeOneAndRejectedAtTypeZero() {
        var checker = TypeChecker()
        XCTAssertNoThrow(try checker.checkTermMatchesType(.prop, expected: .universe(1)))
        XCTAssertNoThrow(try checker.checkTermMatchesType(.prop, expected: .universe(2)))
        XCTAssertThrowsError(
            try checker.checkTermMatchesType(.prop, expected: .universe(0))
        ) { error in
            guard case .typeMismatch = error as? TypeError else {
                return XCTFail("Expected typeMismatch, got \(error)")
            }
        }
    }

    /// Quantifying over Prop still uses `max`. Π(p : Prop). Nat : Type₁, and
    /// Π(p : Prop). Prop : Type₁.
    func testPiOverPropUsesThePredicativeRule() throws {
        let overNat = Term.pi(param: "p", type: .prop, body: nat)
        XCTAssertEqual(
            try TypeChecker.typeCheck(term: overNat, declarations: try natEnvironment()),
            .universe(1)
        )
        let overProp = Term.pi(param: "p", type: .prop, body: .prop)
        XCTAssertEqual(try TypeChecker.typeCheck(term: overProp), .universe(1))
    }

    /// A product whose codomain inhabits Prop inhabits Prop.
    /// Π(A : Type₀). Prop stays Type₁, because Prop itself inhabits Type₁.
    func testProductIntoPropIsProp() throws {
        let env = try natEnvironment()
        let quantified = Term.pi(param: "A", type: .universe(0), body: .variable("Q"))
        XCTAssertEqual(
            try TypeChecker.typeCheck(
                term: quantified,
                declarations: env,
                environment: ["Q": .prop]
            ),
            .prop
        )
        let higher = Term.pi(param: "A", type: .universe(1), body: .variable("Q"))
        XCTAssertEqual(
            try TypeChecker.typeCheck(term: higher, environment: ["Q": .prop]),
            .prop
        )
        let nested = Term.pi(
            param: "A",
            type: .universe(0),
            body: Term.pi(param: "x", type: .variable("A"), body: .variable("Q"))
        )
        XCTAssertEqual(
            try TypeChecker.typeCheck(term: nested, environment: ["Q": .prop]),
            .prop
        )
        let implication = Term.pi(param: "h", type: .variable("Q"), body: .variable("Q"))
        XCTAssertEqual(
            try TypeChecker.typeCheck(term: implication, environment: ["Q": .prop]),
            .prop
        )
        let intoNat = Term.pi(param: "h", type: .variable("Q"), body: nat)
        XCTAssertEqual(
            try TypeChecker.typeCheck(
                term: intoNat,
                declarations: env,
                environment: ["Q": .prop]
            ),
            .universe(0)
        )
        let sortCodomain = Term.pi(param: "A", type: .universe(0), body: .prop)
        XCTAssertEqual(try TypeChecker.typeCheck(term: sortCodomain), .universe(1))

        let proof = Term.abstraction(param: "A", type: .universe(0), body: .variable("q"))
        let proofType = try TypeChecker.typeCheck(
            term: proof,
            environment: ["Q": .prop, "q": .variable("Q")]
        )
        XCTAssertEqual(proofType, quantified)
        let applied = Term.application(function: proof, argument: nat)
        XCTAssertEqual(
            try TypeChecker.typeCheck(
                term: applied,
                declarations: env,
                environment: ["Q": .prop, "q": .variable("Q")]
            ),
            .variable("Q")
        )
    }

    /// A term of type Type₀ is accepted where Type₁ is expected. The sorts stay apart.
    func testLowerUniverseIsAcceptedWhereHigherUniverseIsExpected() throws {
        var checker = TypeChecker()
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(
                .variable("A"),
                expected: .universe(1),
                environment: ["A": .universe(0)]
            )
        )
        XCTAssertFalse(try Conversion().areDefinitionallyEqual(.universe(0), .universe(1)))

        XCTAssertThrowsError(
            try checker.checkTermMatchesType(
                .variable("B"),
                expected: .universe(0),
                environment: ["B": .universe(1)]
            )
        ) { error in
            guard case .typeMismatch = error as? TypeError else {
                return XCTFail("Expected typeMismatch, got \(error)")
            }
        }
    }

    /// Π(x : A). Type₀ is accepted where Π(x : A). Type₁ is expected.
    /// A different domain is not.
    func testPiCumulativityRaisesCodomainOnly() throws {
        let domain = Term.variable("A")
        let term = Term.abstraction(param: "x", type: domain, body: .variable("B"))
        let sameDomain = Term.pi(param: "x", type: domain, body: .universe(1))
        var checker = TypeChecker()
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(
                term,
                expected: sameDomain,
                environment: ["A": .universe(0), "B": .universe(0)]
            )
        )
        XCTAssertFalse(
            try Conversion().areDefinitionallyEqual(
                Term.pi(param: "x", type: domain, body: .universe(0)),
                sameDomain
            )
        )

        let widerDomain = Term.pi(param: "x", type: .universe(1), body: .universe(1))
        XCTAssertThrowsError(
            try checker.checkTermMatchesType(
                term,
                expected: widerDomain,
                environment: ["A": .universe(0), "B": .universe(0)]
            )
        ) { error in
            guard case .typeMismatch = error as? TypeError else {
                return XCTFail("Expected typeMismatch, got \(error)")
            }
        }
    }

    /// Π(x : Type₁). Type₀ is accepted where Π(x : Type₀). Type₁ is expected.
    /// The other direction is rejected. The two products stay apart.
    func testPiCumulativityIsContravariantOnTheDomain() throws {
        let wide = Term.abstraction(param: "x", type: .universe(1), body: .variable("B"))
        let narrowExpected = Term.pi(param: "x", type: .universe(0), body: .universe(1))
        var checker = TypeChecker()
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(
                wide,
                expected: narrowExpected,
                environment: ["B": .universe(0)]
            )
        )
        XCTAssertFalse(
            try Conversion().areDefinitionallyEqual(
                Term.pi(param: "x", type: .universe(1), body: .universe(0)),
                narrowExpected
            )
        )

        let narrow = Term.abstraction(param: "x", type: .universe(0), body: .variable("B"))
        let wideExpected = Term.pi(param: "x", type: .universe(1), body: .universe(1))
        XCTAssertThrowsError(
            try checker.checkTermMatchesType(
                narrow,
                expected: wideExpected,
                environment: ["B": .universe(0)]
            )
        ) { error in
            guard case .typeMismatch = error as? TypeError else {
                return XCTFail("Expected typeMismatch, got \(error)")
            }
        }
    }

    // MARK: - Inductive parameter cumulativity

    /// `List : Π(A : Type₂). Type₃`. The parameter domain accepts both universes, and the
    /// inductive sits strictly above it, so the constructors stay predicative.
    func testCovariantListParameterIsCumulative() throws {
        let env = try listEnvironment()
        let lower = apply("List", .universe(0))
        let upper = apply("List", .universe(1))
        var checker = TypeChecker(declarations: env)
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(.variable("xs"), expected: upper, environment: ["xs": lower])
        )
        assertTypeMismatch(
            checker: &checker,
            .variable("xs"),
            expected: lower,
            environment: ["xs": upper]
        )
        XCTAssertFalse(try Conversion().areDefinitionallyEqual(lower, upper))
    }

    func testCovariantParameterLiftsWhenTheIndexMatches() throws {
        var env = try natEnvironment()
        let parameter = Term.universe(2)
        let element = Term.variable("A")
        let index = Term.variable("n")
        try env.add(Declaration(
            name: "Vec",
            kind: .inductive,
            type: Term.pi(param: "A", type: parameter, body: Term.pi(param: "n", type: nat, body: .universe(3)))
        ))
        try env.add(Declaration(
            name: "vnil",
            kind: .constructor,
            type: Term.pi(param: "A", type: parameter, body: apply("Vec", element, .variable("zero")))
        ))
        try env.add(Declaration(
            name: "vcons",
            kind: .constructor,
            type: Term.pi(
                param: "A",
                type: parameter,
                body: Term.pi(
                    param: "n",
                    type: nat,
                    body: Term.pi(
                        param: "h",
                        type: element,
                        body: Term.pi(
                            param: "t",
                            type: apply("Vec", element, index),
                            body: apply("Vec", element, apply("succ", index))
                        )
                    )
                )
            )
        ))
        try env.closeInductive("Vec")

        let lower = apply("Vec", .universe(0), .variable("zero"))
        let upper = apply("Vec", .universe(1), .variable("zero"))
        let shifted = apply("Vec", .universe(1), apply("succ", .variable("zero")))
        var checker = TypeChecker(declarations: env)
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(.variable("v"), expected: upper, environment: ["v": lower])
        )
        assertTypeMismatch(checker: &checker, .variable("v"), expected: shifted, environment: ["v": lower])
        XCTAssertFalse(try Conversion().areDefinitionallyEqual(lower, upper))
    }

    func testContravariantParameterLiftsTheOtherWay() throws {
        let env = try predicateEnvironment()
        let smaller = apply("Pred", .universe(0))
        let larger = apply("Pred", .universe(1))
        var checker = TypeChecker(declarations: env)
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(.variable("p"), expected: smaller, environment: ["p": larger])
        )
        assertTypeMismatch(checker: &checker, .variable("p"), expected: larger, environment: ["p": smaller])
        XCTAssertFalse(try Conversion().areDefinitionallyEqual(smaller, larger))
    }

    func testParameterOccurringBothWaysDoesNotLift() throws {
        let parameter = Term.universe(2)
        let element = Term.variable("A")
        var env = DeclarationEnvironment()
        try env.add(Declaration(
            name: "Inv",
            kind: .inductive,
            type: Term.pi(param: "A", type: parameter, body: .universe(3))
        ))
        try env.add(Declaration(
            name: "mk",
            kind: .constructor,
            type: Term.pi(
                param: "A",
                type: parameter,
                body: Term.pi(
                    param: "x",
                    type: element,
                    body: Term.pi(
                        param: "f",
                        type: Term.pi(param: "_", type: element, body: .variable("Nat")),
                        body: apply("Inv", element)
                    )
                )
            )
        ))
        try env.closeInductive("Inv")

        var checker = TypeChecker(declarations: env)
        assertTypeMismatch(
            checker: &checker,
            .variable("v"),
            expected: apply("Inv", .universe(1)),
            environment: ["v": apply("Inv", .universe(0))]
        )
        assertTypeMismatch(
            checker: &checker,
            .variable("v"),
            expected: apply("Inv", .universe(0)),
            environment: ["v": apply("Inv", .universe(1))]
        )
    }

    func testEachCovariantParameterLiftsOnItsOwn() throws {
        let env = try pairEnvironment()
        let same = apply("Pair", .universe(0), .universe(0))
        var checker = TypeChecker(declarations: env)
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(
                .variable("p"),
                expected: apply("Pair", .universe(1), .universe(0)),
                environment: ["p": same]
            )
        )
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(
                .variable("p"),
                expected: apply("Pair", .universe(0), .universe(1)),
                environment: ["p": same]
            )
        )
        assertTypeMismatch(
            checker: &checker,
            .variable("p"),
            expected: same,
            environment: ["p": apply("Pair", .universe(1), .universe(0))]
        )
        XCTAssertFalse(
            try Conversion().areDefinitionallyEqual(same, apply("Pair", .universe(1), .universe(1)))
        )
    }

    /// `Wrap` stores a closed `List A`. List's covariant parameter is composed through,
    /// so `Wrap Type₀ ≤ Wrap Type₁`.
    func testClosedForeignInductiveParameterComposes() throws {
        let env = try wrapListEnvironment()
        let lower = apply("Wrap", .universe(0))
        let upper = apply("Wrap", .universe(1))
        var checker = TypeChecker(declarations: env)
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(.variable("w"), expected: upper, environment: ["w": lower])
        )
        assertTypeMismatch(
            checker: &checker,
            .variable("w"),
            expected: lower,
            environment: ["w": upper]
        )
        XCTAssertFalse(try Conversion().areDefinitionallyEqual(lower, upper))
    }

    /// Mutual Tree/Forest share a covariant parameter; the fixpoint lets both lift.
    func testMutualInductiveParameterLifts() throws {
        let env = try mutualTreeForestEnvironment()
        var checker = TypeChecker(declarations: env)
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(
                .variable("t"),
                expected: apply("Tree", .universe(1)),
                environment: ["t": apply("Tree", .universe(0))]
            )
        )
        assertTypeMismatch(
            checker: &checker,
            .variable("t"),
            expected: apply("Tree", .universe(0)),
            environment: ["t": apply("Tree", .universe(1))]
        )
        XCTAssertNoThrow(
            try checker.checkTermMatchesType(
                .variable("f"),
                expected: apply("Forest", .universe(1)),
                environment: ["f": apply("Forest", .universe(0))]
            )
        )
        assertTypeMismatch(
            checker: &checker,
            .variable("f"),
            expected: apply("Forest", .universe(0)),
            environment: ["f": apply("Forest", .universe(1))]
        )
        XCTAssertFalse(
            try Conversion().areDefinitionallyEqual(
                apply("Tree", .universe(0)),
                apply("Tree", .universe(1))
            )
        )
    }

    func testLetSubstitutesValueAndHasBodyType() throws {
        let env = try natEnvironment()
        let term = Term.localLet(
            name: "x",
            type: nat,
            value: .variable("zero"),
            body: Term.application(function: .variable("succ"), argument: .variable("x"))
        )
        XCTAssertEqual(
            try term.reduced(),
            Term.application(function: .variable("succ"), argument: .variable("zero"))
        )
        let inferred = try TypeChecker.typeCheck(term: term, declarations: env)
        XCTAssertEqual(inferred, nat)
    }

    func testLetRejectsValueOfTheWrongType() throws {
        let env = try natEnvironment()
        let term = Term.localLet(
            name: "x",
            type: nat,
            value: .universe(0),
            body: .variable("x")
        )
        XCTAssertThrowsError(
            try TypeChecker.typeCheck(term: term, declarations: env)
        )
    }

    // MARK: - Identity (ACCEPT / REJECT)

    func testIdentityHasPiType() throws {
        let identity = Term.abstraction(
            param: "x",
            type: .universe(0),
            body: .variable("x")
        )
        let inferred = try TypeChecker.typeCheck(term: identity)
        XCTAssertEqual(
            inferred,
            Term.pi(param: "x", type: .universe(0), body: .universe(0))
        )
    }

    func testIdentityAppliedToUniverseZero() throws {
        let identity = Term.abstraction(
            param: "x",
            type: .universe(1),
            body: .variable("x")
        )
        let applied = Term.application(function: identity, argument: .universe(0))
        let inferred = try TypeChecker.typeCheck(term: applied)
        XCTAssertEqual(inferred, .universe(1))
        XCTAssertEqual(try applied.reduced(), .universe(0))
    }

    func testLambdaDomainMustBeAType() {
        let garbage = Term.application(function: .universe(0), argument: .universe(0))
        let lam = Term.abstraction(param: "x", type: garbage, body: .variable("x"))
        XCTAssertThrowsError(try TypeChecker.typeCheck(term: lam)) { error in
            guard error is TypeError else {
                return XCTFail("Expected TypeError, got \(error)")
            }
        }
    }

    func testIdentityAtTypeZeroRejectsSelfApplication() {
        let identity = Term.abstraction(
            param: "x",
            type: .universe(0),
            body: .variable("x")
        )
        XCTAssertThrowsError(
            try TypeChecker.typeCheck(term: .application(function: identity, argument: identity))
        ) { error in
            guard case .typeMismatch = error as? TypeError else {
                return XCTFail("Expected typeMismatch, got \(error)")
            }
        }
    }

    func testSuccZeroHasTypeNat() throws {
        let succZero = Term.application(function: .variable("succ"), argument: .variable("zero"))
        let inferred = try TypeChecker.typeCheck(
            term: succZero,
            declarations: try natEnvironment()
        )
        XCTAssertEqual(inferred, nat)
    }

    // MARK: - Capture

    /// `[z := x]` in `λx. z` must leave a *free* `x` in the body — not a bound index.
    func testSubstitutionDoesNotCaptureBinder() {
        let term = Term.abstraction(param: "x", type: .universe(0), body: .variable("z"))
        let result = term.substituting(name: "z", with: .variable("x"))

        guard case .abstraction(_, _, let rawBody) = result.kind else {
            return XCTFail("expected abstraction")
        }
        XCTAssertEqual(rawBody, Term.variable("x"))
        XCTAssertEqual(rawBody.instantiated(with: .variable("anything")), Term.variable("x"))

        XCTAssertNotEqual(
            result,
            Term.abstraction(param: "x", type: .universe(0), body: .variable("x"))
        )
        XCTAssertEqual(
            result,
            Term.abstraction(param: "ignored", type: .universe(0), body: .variable("x"))
        )
    }

    // MARK: - Occurs check

    func testUnificationRejectsOccursCheck() {
        var context: [String: Term] = [:]
        XCTAssertThrowsError(
            try Unifier.unify(
                .hole("T"),
                .pi(param: "x", type: .hole("T"), body: .universe(0)),
                context: &context
            )
        ) { error in
            guard case .occursCheckFailed(let meta, _) = error as? UnificationError else {
                return XCTFail("Expected occursCheckFailed, got \(error)")
            }
            XCTAssertEqual(meta, "T")
        }
        XCTAssertNil(context["T"])
    }

    // MARK: - Fuel / non-termination of reduction

    func testOmegaReductionExhaustsFuel() {
        let xx = Term.abstraction(
            param: "x",
            type: .universe(0),
            body: .application(function: .variable("x"), argument: .variable("x"))
        )
        let omega = Term.application(function: xx, argument: xx)
        var budget = ReductionBudget(steps: 5)
        XCTAssertThrowsError(try omega.reduced(budget: &budget)) { error in
            XCTAssertEqual(error as? ReductionError, .outOfFuel)
        }
    }

    // MARK: - Theorem holes

    func testTheoremRejectsUnsolvedHole() {
        var checker = TypeChecker()
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(
                    name: "bad",
                    kind: .theorem,
                    type: .pi(param: "x", type: .universe(0), body: .universe(0)),
                    value: .hole("p")
                )
            )
        ) { error in
            guard case .unresolvedHole(let hole, _) = error as? TypeError else {
                return XCTFail("Expected unresolvedHole, got \(error)")
            }
            XCTAssertEqual(hole, "p")
        }
    }

    // MARK: - Axiom quarantine

    func testAxiomDoesNotDeltaUnfold() throws {
        var checker = TypeChecker(declarations: try natEnvironment())
        try checker.checkDeclaration(
            Declaration(name: "box", kind: .definition, type: nat, value: .variable("zero"))
        )
        try checker.checkDeclaration(
            Declaration(name: "locked", kind: .axiom, type: nat, value: .variable("zero"))
        )

        let unfolding = checker.conversionUnfolding()
        XCTAssertEqual(unfolding["box"], .variable("zero"))
        XCTAssertNil(unfolding["locked"])

        let conversion = Conversion()
        XCTAssertTrue(
            try conversion.areDefinitionallyEqual(
                .variable("box"),
                .variable("zero"),
                unfolding: unfolding
            )
        )
        XCTAssertFalse(
            try conversion.areDefinitionallyEqual(
                .variable("locked"),
                .variable("zero"),
                unfolding: unfolding
            )
        )
    }

    // MARK: - Inductive hygiene

    func testMatchRejectedBeforeInductiveClose() throws {
        var env = DeclarationEnvironment()
        try env.add(Declaration(name: "Nat", kind: .inductive, type: .universe(0)))
        try env.add(Declaration(name: "zero", kind: .constructor, type: nat))

        let matchOnZero = Term.match(
            scrutinee: .variable("zero"),
            motive: Term.constantMotive(scrutineeType: nat, returnType: .universe(0)),
            cases: ["zero": .universe(0)]
        )
        XCTAssertThrowsError(
            try TypeChecker.typeCheck(term: matchOnZero, declarations: env)
        ) { error in
            XCTAssertEqual(error as? TypeError, .inductiveNotClosed("Nat"))
        }
    }

    func testUnknownMatchConstructorRejected() throws {
        let matchOnZero = Term.match(
            scrutinee: .variable("zero"),
            motive: Term.constantMotive(scrutineeType: nat, returnType: .universe(0)),
            cases: [
                "zero": .universe(0),
                "succ": Term.abstraction(param: "n", type: nat, body: .universe(0)),
                "bogus": .universe(0),
            ]
        )
        XCTAssertThrowsError(
            try TypeChecker.typeCheck(
                term: matchOnZero,
                declarations: try natEnvironment()
            )
        ) { error in
            XCTAssertEqual(error as? TypeError, .unknownMatchConstructor("bogus"))
        }
    }

    func testEnvAddRejectsValuedDefinitionWithoutChecker() throws {
        var env = try natEnvironment()
        XCTAssertThrowsError(
            try env.add(
                Declaration(name: "z", kind: .definition, type: nat, value: .variable("zero"))
            )
        ) { error in
            XCTAssertEqual(
                error as? DeclarationEnvironmentError,
                .requiresTypeChecker("z")
            )
        }
    }

    // MARK: - Negativity / impredicativity

    func testRejectsNegativeInductiveConstructor() throws {
        let bad = Term.variable("Bad")
        let negativeArg = Term.pi(param: "x", type: bad, body: bad)
        let constructorType = Term.pi(param: "f", type: negativeArg, body: bad)

        var checker = TypeChecker()
        try checker.checkDeclaration(Declaration(name: "Bad", kind: .inductive, type: .universe(0)))
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(name: "evil", kind: .constructor, type: constructorType)
            )
        ) { error in
            guard case .nonStrictlyPositive(let inductive, _) = error as? TypeError else {
                return XCTFail("Expected nonStrictlyPositive, got \(error)")
            }
            XCTAssertEqual(inductive, "Bad")
        }
    }

    func testRejectsImpredicativeConstructorQuantifyingSameUniverse() throws {
        var checker = TypeChecker()
        try checker.checkDeclaration(Declaration(name: "I", kind: .inductive, type: .universe(0)))
        let constructorType = Term.pi(
            param: "A",
            type: .universe(0),
            body: .variable("I")
        )
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(name: "c", kind: .constructor, type: constructorType)
            )
        ) { error in
            guard case .impredicativeQuantification(let inductive, let level, _) = error as? TypeError else {
                return XCTFail("Expected impredicativeQuantification, got \(error)")
            }
            XCTAssertEqual(inductive, "I")
            XCTAssertEqual(level, .literal(0))
        }
    }

    // MARK: - Termination

    func testRejectsBareSelfApplicationLoop() throws {
        let loop = Term.abstraction(
            param: "n",
            type: nat,
            body: .application(function: .variable("loop"), argument: .variable("n"))
        )
        var checker = TypeChecker(declarations: try natEnvironment())
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(
                    name: "loop",
                    kind: .definition,
                    type: .pi(param: "n", type: nat, body: nat),
                    value: loop
                )
            )
        ) { error in
            XCTAssertEqual(error as? TypeError, .unsupportedTermination("loop"))
        }
    }

    // MARK: - Subject Reduction (Type Preservation under Beta-Reduction)

    func testSubjectReductionSimpleBeta() throws {
        let env = try natEnvironment()
        let succ = Term.variable("succ")
        let zero = Term.variable("zero")

        let fn = Term.abstraction(
            param: "x",
            type: nat,
            body: .application(function: succ, argument: .variable("x"))
        )
        let unreduced = Term.application(function: fn, argument: zero)
        let reduced = try unreduced.reduced()

        let unreducedType = try TypeChecker.typeCheck(term: unreduced, declarations: env)
        let reducedType = try TypeChecker.typeCheck(term: reduced, declarations: env)

        XCTAssertEqual(unreducedType, nat)
        XCTAssertEqual(reducedType, nat)
        XCTAssertEqual(reduced, .application(function: succ, argument: zero))
    }

    func testSubjectReductionPolymorphicIdentity() throws {
        let env = try natEnvironment()
        let zero = Term.variable("zero")

        // polyId = λ(A : Type 0). λ(x : A). x
        let polyId = Term.abstraction(
            param: "A",
            type: .universe(0),
            body: .abstraction(
                param: "x",
                type: .variable("A"),
                body: .variable("x")
            )
        )
        // (polyId Nat zero)
        let app1 = Term.application(function: polyId, argument: nat)
        let app2 = Term.application(function: app1, argument: zero)
        let reduced = try app2.reduced()

        let app2Type = try TypeChecker.typeCheck(term: app2, declarations: env)
        let reducedType = try TypeChecker.typeCheck(term: reduced, declarations: env)

        XCTAssertEqual(app2Type, nat)
        XCTAssertEqual(reducedType, nat)
        XCTAssertEqual(reduced, zero)
    }

    func testSubjectReductionTwiceApplication() throws {
        let env = try natEnvironment()
        let succ = Term.variable("succ")
        let zero = Term.variable("zero")
        let natToNat = Term.pi(param: "_", type: nat, body: nat)

        // twice = λ(f : Nat -> Nat). λ(x : Nat). f (f x)
        let twice = Term.abstraction(
            param: "f",
            type: natToNat,
            body: .abstraction(
                param: "x",
                type: nat,
                body: .application(
                    function: .variable("f"),
                    argument: .application(function: .variable("f"), argument: .variable("x"))
                )
            )
        )
        // succLam = λ(y : Nat). succ y
        let succLam = Term.abstraction(
            param: "y",
            type: nat,
            body: .application(function: succ, argument: .variable("y"))
        )
        // (twice succLam zero)
        let term = Term.application(
            function: .application(function: twice, argument: succLam),
            argument: zero
        )
        let reduced = try term.reduced()

        let termType = try TypeChecker.typeCheck(term: term, declarations: env)
        let reducedType = try TypeChecker.typeCheck(term: reduced, declarations: env)

        let expectedResult = Term.application(
            function: succ,
            argument: .application(function: succ, argument: zero)
        )
        XCTAssertEqual(termType, nat)
        XCTAssertEqual(reducedType, nat)
        XCTAssertEqual(reduced, expectedResult)
    }

    // MARK: - Girard's / Hurkens' Paradox (Universe Inconsistency)

    func testGirardTypeInTypeLoopRejectedAcrossUniverses() {
        var checker = TypeChecker()
        for level in 0...3 {
            XCTAssertThrowsError(
                try checker.checkTermMatchesType(.universe(level), expected: .universe(level))
            ) { error in
                guard case .typeMismatch(let expected, let actual) = error as? TypeError else {
                    return XCTFail("Expected typeMismatch for universe level \(level), got \(error)")
                }
                XCTAssertEqual(expected, .universe(level))
                XCTAssertEqual(actual, .universe(level + 1))
            }
        }
    }

    /// Hurkens' paradox relies on impredicative powerset / function types collapsing into the same universe.
    /// In Axiom, (Type 0 -> Type 0) strictly lives in Type 1, never Type 0.
    func testHurkensParadoxUniverseCyclePrevented() throws {
        let arrowType = Term.pi(param: "_", type: .universe(0), body: .universe(0))
        let inferred = try TypeChecker.typeCheck(term: arrowType)
        XCTAssertEqual(inferred, .universe(1))
        XCTAssertNotEqual(inferred, .universe(0))
    }

    // MARK: - Burali-Forti (Impredicative Universe Overflow)

    func testBuraliFortiImpredicativeQuantificationRejected() throws {
        var checker = TypeChecker()
        // In Burali-Forti, one attempts to define an inductive Ord : Type 0 containing self-quantification over Type 0
        try checker.checkDeclaration(Declaration(name: "Ord", kind: .inductive, type: .universe(0)))
        let ord = Term.variable("Ord")
        let badConstructorType = Term.pi(
            param: "f",
            type: .universe(0),
            body: ord
        )
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(name: "sup", kind: .constructor, type: badConstructorType)
            )
        ) { error in
            guard case .impredicativeQuantification(let inductive, let level, _) = error as? TypeError else {
                return XCTFail("Expected impredicativeQuantification, got \(error)")
            }
            XCTAssertEqual(inductive, "Ord")
            XCTAssertEqual(level, .literal(0))
        }
    }

    // MARK: - Curry's Paradox / Untyped Self-Application

    func testCurrysParadoxSelfApplicationRejected() {
        // λx. x x cannot be typed in predicative CIC
        let xx = Term.abstraction(
            param: "x",
            type: .universe(0),
            body: .application(function: .variable("x"), argument: .variable("x"))
        )
        XCTAssertThrowsError(try TypeChecker.typeCheck(term: xx)) { error in
            guard error is TypeError else {
                return XCTFail("Expected TypeError for self-application, got \(error)")
            }
        }
    }

    // MARK: - Shadowing and Nested Reductions

    func testNestedBinderShadowingPreservesType() throws {
        let env = try natEnvironment()
        let zero = Term.variable("zero")

        // (λx : Nat. (λx : Nat. x) x) zero
        let inner = Term.abstraction(param: "x", type: nat, body: .variable("x"))
        let outer = Term.abstraction(
            param: "x",
            type: nat,
            body: .application(function: inner, argument: .variable("x"))
        )
        let app = Term.application(function: outer, argument: zero)
        let reduced = try app.reduced()

        let appType = try TypeChecker.typeCheck(term: app, declarations: env)
        let reducedType = try TypeChecker.typeCheck(term: reduced, declarations: env)

        XCTAssertEqual(appType, nat)
        XCTAssertEqual(reducedType, nat)
        XCTAssertEqual(reduced, zero)
    }

    /// Same surface hint on nested binders must not collapse distinct de Bruijn levels
    /// into one environment entry (type confusion / variable capture).
    func testSameHintNestedBindersFreshenPreserveOuterReference() throws {
        var env = try natEnvironment()
        try env.add(Declaration(name: "False", kind: .inductive, type: .universe(0)))
        try env.closeInductive("False")
        let falseType = Term.variable("False")

        // λx:Nat. λx:False. #1  — body refers to the *outer* Nat binder
        let term = Term.rawAbstraction(
            hint: "x",
            type: nat,
            body: Term.rawAbstraction(
                hint: "x",
                type: falseType,
                body: Term.rawBoundVariable(1)
            )
        )

        let inferred = try TypeChecker.typeCheck(term: term, declarations: env)
        let expected = Term.pi(
            param: "x",
            type: nat,
            body: Term.pi(param: "#0", type: falseType, body: nat)
        )
        XCTAssertEqual(inferred, expected)
    }

    /// Π(A : Type₀). Π(A : False). #1 — the codomain is the outer binder, a type.
    /// Shadowing would look that binder up as False and reject a well-formed Π.
    func testSameHintNestedPiPreservesOuterBinderSort() throws {
        var env = try natEnvironment()
        try env.add(Declaration(name: "False", kind: .inductive, type: .universe(0)))
        try env.closeInductive("False")
        let falseType = Term.variable("False")

        let term = Term.rawPi(
            hint: "A",
            type: .universe(0),
            body: Term.rawPi(
                hint: "A",
                type: falseType,
                body: Term.rawBoundVariable(1)
            )
        )

        let inferred = try TypeChecker.typeCheck(term: term, declarations: env)
        XCTAssertEqual(inferred, .universe(1))
    }

    /// Checking λx:Nat. λx:False. #1 against its Π type must keep the outer binder.
    /// This path passes an expected type, so it does not use the inference spine.
    func testSameHintNestedAbstractionCheckedAgainstExpectedTypePreservesOuterBinder() throws {
        var env = try natEnvironment()
        try env.add(Declaration(name: "False", kind: .inductive, type: .universe(0)))
        try env.closeInductive("False")
        let falseType = Term.variable("False")

        let value = Term.rawAbstraction(
            hint: "x",
            type: nat,
            body: Term.rawAbstraction(
                hint: "x",
                type: falseType,
                body: Term.rawBoundVariable(1)
            )
        )
        let declaredType = Term.pi(
            param: "x",
            type: nat,
            body: Term.pi(param: "x", type: falseType, body: nat)
        )

        var checker = TypeChecker(declarations: env)
        XCTAssertNoThrow(
            try checker.checkDeclaration(
                Declaration(
                    name: "pickOuter",
                    kind: .definition,
                    type: declaredType,
                    value: value
                )
            )
        )
    }

    // MARK: - Pi universe level (predicativity)

    /// Axiom's Π rule uses the sort of each component (Typeₙ : Typeₙ₊₁), so
    /// (Type₀ → Type₁) : Type₂ and (Type₀ → Type₀) : Type₁.
    func testPiUniverseLevelIsMaxOfDomainAndCodomain() throws {
        let pi = Term.pi(
            param: "A",
            type: .universe(0),
            body: .universe(1)
        )
        let inferred = try TypeChecker.typeCheck(term: pi)
        XCTAssertEqual(inferred, .universe(2))
    }

    func testPiWithEqualUniverseLevelsStaysAtThatLevel() throws {
        let pi = Term.pi(
            param: "A",
            type: .universe(0),
            body: .universe(0)
        )
        let inferred = try TypeChecker.typeCheck(term: pi)
        XCTAssertEqual(inferred, .universe(1))
    }

    // MARK: - Known kernel regression battery

    /// Patterns adapted from historical Coq/Lean critical-bug classes. Every case must REJECT.
    func testKnownKernelRegressionBatteryRejectsAll() throws {
        let natEnv = try natEnvironment()

        // Class: Type : Type (Girard)
        var checker = TypeChecker()
        XCTAssertThrowsError(
            try checker.checkTermMatchesType(.universe(0), expected: .universe(0))
        )

        // Class: lambda domain not a sort (Lean differential finding)
        let garbageDomain = Term.application(function: .universe(0), argument: .universe(0))
        XCTAssertThrowsError(
            try TypeChecker.typeCheck(
                term: .abstraction(param: "x", type: garbageDomain, body: .variable("x"))
            )
        )

        // Class: negative inductive occurrence
        try checker.checkDeclaration(Declaration(name: "Bad", kind: .inductive, type: .universe(0)))
        let bad = Term.variable("Bad")
        let negativeArg = Term.pi(param: "x", type: bad, body: bad)
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(
                    name: "evil",
                    kind: .constructor,
                    type: .pi(param: "f", type: negativeArg, body: bad)
                )
            )
        )

        // Class: match before inductive close
        var openEnv = DeclarationEnvironment()
        try openEnv.add(Declaration(name: "Nat", kind: .inductive, type: .universe(0)))
        try openEnv.add(Declaration(name: "zero", kind: .constructor, type: nat))
        XCTAssertThrowsError(
            try TypeChecker.typeCheck(
                term: .match(
                    scrutinee: .variable("zero"),
                    motive: Term.constantMotive(scrutineeType: nat, returnType: .universe(0)),
                    cases: ["zero": .universe(0)]
                ),
                declarations: openEnv
            )
        )

        // Class: non-terminating bare recursion
        let loop = Term.abstraction(
            param: "n",
            type: nat,
            body: .application(function: .variable("loop"), argument: .variable("n"))
        )
        var natChecker = TypeChecker(declarations: natEnv)
        XCTAssertThrowsError(
            try natChecker.checkDeclaration(
                Declaration(
                    name: "loop",
                    kind: .definition,
                    type: .pi(param: "n", type: nat, body: nat),
                    value: loop
                )
            )
        )
    }

    func testAxiomMayPostulateFalse() throws {
        var checker = TypeChecker(declarations: try falseEnvironment())
        XCTAssertNoThrow(
            try checker.checkDeclaration(
                Declaration(name: "bad", kind: .axiom, type: .variable("False"))
            )
        )
    }

    func testValuelessTheoremOfFalseIsRejected() throws {
        var checker = TypeChecker(declarations: try falseEnvironment())
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(name: "bad", kind: .theorem, type: .variable("False"))
            )
        ) { error in
            XCTAssertEqual(
                error as? TypeError,
                .inconsistentDeclaration("bad", .variable("False"))
            )
        }
    }

    func testDefinitionOfFalseFromAnAxiomIsRejected() throws {
        var checker = TypeChecker(declarations: try falseEnvironment())
        try checker.checkDeclaration(
            Declaration(name: "bad", kind: .axiom, type: .variable("False"))
        )
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(
                    name: "boom",
                    kind: .definition,
                    type: .variable("False"),
                    value: .variable("bad")
                )
            )
        ) { error in
            XCTAssertEqual(
                error as? TypeError,
                .inconsistentDeclaration("boom", .variable("False"))
            )
        }
    }

    func testFunctionOnFalseIsAllowed() throws {
        let falseType = Term.variable("False")
        var checker = TypeChecker(declarations: try falseEnvironment())
        XCTAssertNoThrow(
            try checker.checkDeclaration(
                Declaration(
                    name: "id",
                    kind: .theorem,
                    type: Term.pi(param: "x", type: falseType, body: falseType),
                    value: Term.abstraction(param: "x", type: falseType, body: .variable("x"))
                )
            )
        )
    }

    func testValuelessFunctionIntoFalseIsRejected() throws {
        var env = try natEnvironment()
        try env.add(Declaration(name: "False", kind: .inductive, type: .universe(0)))
        try env.closeInductive("False")
        var checker = TypeChecker(declarations: env)
        let intoFalse = Term.pi(param: "n", type: nat, body: .variable("False"))
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(name: "bad", kind: .theorem, type: intoFalse)
            )
        ) { error in
            XCTAssertEqual(error as? TypeError, .inconsistentDeclaration("bad", intoFalse))
        }
    }

    func testClosingEmptyInductiveRejectsAnEarlierInhabitant() throws {
        var env = DeclarationEnvironment()
        let falseType = Term.variable("False")
        try env.add(Declaration(name: "False", kind: .inductive, type: .universe(0)))
        try env.add(Declaration(name: "bad", kind: .theorem, type: falseType))
        XCTAssertThrowsError(try env.closeInductive("False")) { error in
            XCTAssertEqual(
                error as? DeclarationEnvironmentError,
                .inconsistentDeclaration("bad", falseType)
            )
        }
        XCTAssertFalse(env.isInductiveClosed("False"))
    }

    private func falseEnvironment() throws -> DeclarationEnvironment {
        var env = DeclarationEnvironment()
        try env.add(Declaration(name: "False", kind: .inductive, type: .universe(0)))
        try env.closeInductive("False")
        return env
    }

    private func apply(_ name: String, _ arguments: Term...) -> Term {
        arguments.reduce(Term.variable(name)) { Term.application(function: $0, argument: $1) }
    }

    /// `Π(A : Type₂). Type₃`. Both `Type₀` and `Type₁` are legal arguments, and the inductive
    /// universe is strictly above the parameter, so quantification stays predicative.
    private func cumulativeFamilyType() -> Term {
        Term.pi(param: "A", type: .universe(2), body: .universe(3))
    }

    private func listEnvironment() throws -> DeclarationEnvironment {
        let parameter = Term.universe(2)
        let listed = apply("List", .variable("A"))
        var env = DeclarationEnvironment()
        try env.add(Declaration(name: "List", kind: .inductive, type: cumulativeFamilyType()))
        try env.add(Declaration(
            name: "nil",
            kind: .constructor,
            type: Term.pi(param: "A", type: parameter, body: listed)
        ))
        try env.add(Declaration(
            name: "cons",
            kind: .constructor,
            type: Term.pi(
                param: "A",
                type: parameter,
                body: Term.pi(
                    param: "h",
                    type: .variable("A"),
                    body: Term.pi(param: "t", type: listed, body: listed)
                )
            )
        ))
        try env.closeInductive("List")
        return env
    }

    private func predicateEnvironment() throws -> DeclarationEnvironment {
        let parameter = Term.universe(2)
        var env = DeclarationEnvironment()
        try env.add(Declaration(name: "Pred", kind: .inductive, type: cumulativeFamilyType()))
        try env.add(Declaration(
            name: "mk",
            kind: .constructor,
            type: Term.pi(
                param: "A",
                type: parameter,
                body: Term.pi(
                    param: "f",
                    type: Term.pi(param: "_", type: .variable("A"), body: .variable("Nat")),
                    body: apply("Pred", .variable("A"))
                )
            )
        ))
        try env.closeInductive("Pred")
        return env
    }

    private func pairEnvironment() throws -> DeclarationEnvironment {
        let parameter = Term.universe(2)
        var env = DeclarationEnvironment()
        try env.add(Declaration(
            name: "Pair",
            kind: .inductive,
            type: Term.pi(
                param: "A",
                type: parameter,
                body: Term.pi(param: "B", type: parameter, body: .universe(3))
            )
        ))
        try env.add(Declaration(
            name: "mk",
            kind: .constructor,
            type: Term.pi(
                param: "A",
                type: parameter,
                body: Term.pi(
                    param: "B",
                    type: parameter,
                    body: Term.pi(
                        param: "x",
                        type: .variable("A"),
                        body: Term.pi(
                            param: "y",
                            type: .variable("B"),
                            body: apply("Pair", .variable("A"), .variable("B"))
                        )
                    )
                )
            )
        ))
        try env.closeInductive("Pair")
        return env
    }

    private func wrapListEnvironment() throws -> DeclarationEnvironment {
        var env = try listEnvironment()
        let parameter = Term.universe(2)
        let listed = apply("List", .variable("A"))
        try env.add(Declaration(name: "Wrap", kind: .inductive, type: cumulativeFamilyType()))
        try env.add(Declaration(
            name: "wrap",
            kind: .constructor,
            type: Term.pi(
                param: "A",
                type: parameter,
                body: Term.pi(param: "xs", type: listed, body: apply("Wrap", .variable("A")))
            )
        ))
        try env.closeInductive("Wrap")
        return env
    }

    /// `Tree A` stores a `Forest A`; `Forest A` stores a `Tree A`. Same mutual block.
    private func mutualTreeForestEnvironment() throws -> DeclarationEnvironment {
        let parameter = Term.universe(2)
        let element = Term.variable("A")
        var env = DeclarationEnvironment()
        try env.add(Declaration(name: "Tree", kind: .inductive, type: cumulativeFamilyType()))
        try env.add(Declaration(name: "Forest", kind: .inductive, type: cumulativeFamilyType()))
        try env.add(Declaration(
            name: "node",
            kind: .constructor,
            type: Term.pi(
                param: "A",
                type: parameter,
                body: Term.pi(
                    param: "x",
                    type: element,
                    body: Term.pi(
                        param: "children",
                        type: apply("Forest", element),
                        body: apply("Tree", element)
                    )
                )
            )
        ))
        try env.add(Declaration(
            name: "leaf",
            kind: .constructor,
            type: Term.pi(
                param: "A",
                type: parameter,
                body: apply("Forest", element)
            )
        ))
        try env.add(Declaration(
            name: "consForest",
            kind: .constructor,
            type: Term.pi(
                param: "A",
                type: parameter,
                body: Term.pi(
                    param: "t",
                    type: apply("Tree", element),
                    body: Term.pi(
                        param: "f",
                        type: apply("Forest", element),
                        body: apply("Forest", element)
                    )
                )
            )
        ))
        try env.closeInductive(mutualBlock: ["Tree", "Forest"])
        return env
    }

    private func assertTypeMismatch(
        checker: inout TypeChecker,
        _ term: Term,
        expected: Term,
        environment: [String: Term]
    ) {
        XCTAssertThrowsError(
            try checker.checkTermMatchesType(term, expected: expected, environment: environment)
        ) { error in
            guard case .typeMismatch = error as? TypeError else {
                return XCTFail("Expected typeMismatch, got \(error)")
            }
        }
    }
}
