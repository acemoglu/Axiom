import XCTest
@testable import Axiom

final class TerminationTests: XCTestCase {

    private var nat: Term { .variable("Nat") }
    private var succType: Term {
        Term.pi(param: "n", type: nat, body: nat)
    }

    private func natEnvironment() throws -> DeclarationEnvironment {
        var env = DeclarationEnvironment()
        try env.add(Declaration(name: "Nat", kind: .inductive, type: .universe(0)))
        try env.add(Declaration(name: "zero", kind: .constructor, type: nat))
        try env.add(Declaration(name: "succ", kind: .constructor, type: succType))
        try env.closeInductive("Nat")
        return env
    }

    private func natMotive(returnType: Term) -> Term {
        Term.constantMotive(scrutineeType: nat, returnType: returnType)
    }

    func testAllowsNatRecursionOnPredecessor() throws {
        let add = Term.abstraction(
            param: "n",
            type: nat,
            body: Term.abstraction(
                param: "m",
                type: nat,
                body: Term.match(
                    scrutinee: .variable("n"),
                    motive: natMotive(returnType: nat),
                    cases: [
                        "zero": .variable("m"),
                        "succ": Term.abstraction(
                            param: "k",
                            type: nat,
                            body: Term.application(
                                function: .application(
                                    function: .variable("add"),
                                    argument: .variable("k")
                                ),
                                argument: .variable("m")
                            )
                        ),
                    ]
                )
            )
        )

        XCTAssertNoThrow(
            try TerminationChecker().checkDefinition(name: "add", value: add)
        )

        var checker = TypeChecker(declarations: try natEnvironment())
        XCTAssertNoThrow(
            try checker.checkDeclaration(
                Declaration(
                    name: "add",
                    kind: .definition,
                    type: Term.pi(
                        param: "n",
                        type: nat,
                        body: Term.pi(param: "m", type: nat, body: nat)
                    ),
                    value: add
                )
            )
        )
    }

    /// Nested match on a pattern binder: `half (succ (succ m))` descends through `k` then `m`.
    func testAllowsNestedMatchOnStructuralBinder() throws {
        let half = Term.abstraction(
            param: "n",
            type: nat,
            body: Term.match(
                scrutinee: .variable("n"),
                motive: natMotive(returnType: nat),
                cases: [
                    "zero": .variable("zero"),
                    "succ": Term.abstraction(
                        param: "k",
                        type: nat,
                        body: Term.match(
                            scrutinee: .variable("k"),
                            motive: natMotive(returnType: nat),
                            cases: [
                                "zero": .variable("zero"),
                                "succ": Term.abstraction(
                                    param: "m",
                                    type: nat,
                                    body: Term.application(
                                        function: .variable("succ"),
                                        argument: Term.application(
                                            function: .variable("half"),
                                            argument: .variable("m")
                                        )
                                    )
                                ),
                            ]
                        )
                    ),
                ]
            )
        )

        XCTAssertNoThrow(
            try TerminationChecker().checkDefinition(name: "half", value: half)
        )

        var checker = TypeChecker(declarations: try natEnvironment())
        XCTAssertNoThrow(
            try checker.checkDeclaration(
                Declaration(
                    name: "half",
                    kind: .definition,
                    type: Term.pi(param: "n", type: nat, body: nat),
                    value: half
                )
            )
        )
    }

    func testRejectsRecursionOnSameScrutinee() throws {
        let loop = Term.abstraction(
            param: "n",
            type: nat,
            body: Term.match(
                scrutinee: .variable("n"),
                motive: natMotive(returnType: nat),
                cases: [
                    "zero": .variable("n"),
                    "succ": Term.abstraction(
                        param: "k",
                        type: nat,
                        body: Term.application(function: .variable("loop"), argument: .variable("n"))
                    ),
                ]
            )
        )

        var checker = TypeChecker(declarations: try natEnvironment())
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(name: "loop", kind: .definition, type: nat, value: loop)
            )
        ) { error in
            XCTAssertEqual(error as? TypeError, .unsupportedTermination("loop"))
        }
    }

    /// Recursion that shrinks a *non-scrutinee* argument while keeping the matched
    /// parameter unchanged must be rejected — any-argument descent is unsound.
    func testRejectsDescentOnNonScrutineeArgument() throws {
        let bad = Term.abstraction(
            param: "n",
            type: nat,
            body: Term.abstraction(
                param: "m",
                type: nat,
                body: Term.match(
                    scrutinee: .variable("n"),
                    motive: natMotive(returnType: nat),
                    cases: [
                        "zero": .variable("m"),
                        "succ": Term.abstraction(
                            param: "k",
                            type: nat,
                            body: Term.application(
                                function: .application(
                                    function: .variable("bad"),
                                    argument: .variable("n")
                                ),
                                argument: .variable("k")
                            )
                        ),
                    ]
                )
            )
        )

        XCTAssertThrowsError(
            try TerminationChecker().checkDefinition(name: "bad", value: bad)
        ) { error in
            guard case .recursionNotOnSmallerArgument(let name, let callArgument) =
                error as? TerminationError
            else {
                return XCTFail("Expected recursionNotOnSmallerArgument, got \(error)")
            }
            XCTAssertEqual(name, "bad")
            XCTAssertEqual(callArgument, "n")
        }
    }

    func testRejectsRecursionWithoutMatch() throws {
        let loop = Term.abstraction(
            param: "n",
            type: nat,
            body: Term.application(function: .variable("loop"), argument: .variable("n"))
        )

        var checker = TypeChecker(declarations: try natEnvironment())
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(name: "loop", kind: .definition, type: nat, value: loop)
            )
        ) { error in
            XCTAssertEqual(error as? TypeError, .unsupportedTermination("loop"))
        }
    }

    func testRejectsMutualRecursionOnSameScrutinee() throws {
        let fBody = Term.abstraction(
            param: "n",
            type: nat,
            body: Term.match(
                scrutinee: .variable("n"),
                motive: natMotive(returnType: nat),
                cases: [
                    "zero": Term.application(function: .variable("g"), argument: .variable("n")),
                    "succ": Term.abstraction(
                        param: "n",
                        type: nat,
                        body: Term.application(function: .variable("f"), argument: .variable("n"))
                    ),
                ]
            )
        )
        let gBody = Term.abstraction(
            param: "n",
            type: nat,
            body: Term.match(
                scrutinee: .variable("n"),
                motive: natMotive(returnType: nat),
                cases: [
                    "zero": Term.application(function: .variable("f"), argument: .variable("n")),
                    "succ": Term.abstraction(
                        param: "n",
                        type: nat,
                        body: Term.application(function: .variable("g"), argument: .variable("n"))
                    ),
                ]
            )
        )

        let natFun = Term.pi(param: "n", type: nat, body: nat)
        let gDeclaration = Declaration(name: "g", kind: .definition, type: natFun, value: gBody)
        XCTAssertThrowsError(
            try TerminationChecker().checkMutualTermination(
                name: "f",
                value: fBody,
                existingDeclarations: [gDeclaration]
            )
        ) { error in
            guard case .recursionNotOnSmallerArgument(let name, _) = error as? TerminationError else {
                return XCTFail("Expected recursionNotOnSmallerArgument, got \(error)")
            }
            XCTAssertEqual(name, "f")
        }

        var env = try natEnvironment()
        try env.add(Declaration(name: "f", kind: .definition, type: natFun))
        var checker = TypeChecker(declarations: env)
        try checker.checkDeclaration(gDeclaration)
        checker = TypeChecker(declarations: checker.declarations)
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(name: "f", kind: .definition, type: natFun, value: fBody)
            )
        ) { error in
            XCTAssertEqual(error as? TypeError, .unsupportedTermination("f"))
        }
    }

    func testDeclarationEnvironmentRejectsValuedDefinitionWithoutTypeChecker() throws {
        let loop = Term.abstraction(
            param: "n",
            type: .variable("Nat"),
            body: Term.application(function: .variable("loop"), argument: .variable("n"))
        )

        var env = try natEnvironment()
        XCTAssertThrowsError(
            try env.add(
                Declaration(name: "loop", kind: .definition, type: .variable("Nat"), value: loop)
            )
        ) { error in
            XCTAssertEqual(
                error as? DeclarationEnvironmentError,
                .requiresTypeChecker("loop")
            )
        }
    }

    func testDeclarationEnvironmentRejectsNonTerminatingDefinition() throws {
        let loop = Term.abstraction(
            param: "n",
            type: nat,
            body: Term.application(function: .variable("loop"), argument: .variable("n"))
        )

        var checker = TypeChecker(declarations: try natEnvironment())
        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(name: "loop", kind: .definition, type: nat, value: loop)
            )
        ) { error in
            XCTAssertEqual(error as? TypeError, .unsupportedTermination("loop"))
        }
    }

    func testClusterRevalidatesPartnerAddedViaEnvironment() throws {
        let natFun = Term.pi(param: "n", type: nat, body: nat)
        let gBody = Term.abstraction(
            param: "n",
            type: nat,
            body: Term.match(
                scrutinee: .variable("n"),
                motive: natMotive(returnType: nat),
                cases: [
                    "zero": Term.application(function: .variable("f"), argument: .variable("n")),
                    "succ": Term.abstraction(
                        param: "n",
                        type: nat,
                        body: Term.application(function: .variable("g"), argument: .variable("n"))
                    ),
                ]
            )
        )
        let fBody = Term.abstraction(
            param: "n",
            type: nat,
            body: Term.match(
                scrutinee: .variable("n"),
                motive: natMotive(returnType: nat),
                cases: [
                    "zero": Term.application(function: .variable("g"), argument: .variable("n")),
                    "succ": Term.abstraction(
                        param: "n",
                        type: nat,
                        body: Term.application(function: .variable("f"), argument: .variable("n"))
                    ),
                ]
            )
        )

        var env = try natEnvironment()
        let gDeclaration = Declaration(name: "g", kind: .definition, type: natFun, value: gBody)
        try env.add(Declaration(name: "f", kind: .definition, type: natFun))
        var checker = TypeChecker(declarations: env)
        try checker.checkDeclaration(gDeclaration)
        checker = TypeChecker(declarations: checker.declarations)

        XCTAssertThrowsError(
            try checker.checkDeclaration(
                Declaration(name: "f", kind: .definition, type: natFun, value: fBody)
            )
        ) { error in
            XCTAssertEqual(error as? TypeError, .unsupportedTermination("f"))
        }
    }
}
