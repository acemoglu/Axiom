import XCTest
@testable import Axiom

final class SigmaTests: XCTestCase {

    func testSigmaInhabitsMaxUniverse() throws {
        var checker = TypeChecker()
        // Σ(_ : Type₀). Type₁  has sort  Type₂  (max of Type₁ and Type₂).
        let sigma = Term.sigma(
            param: "x",
            type: .universe(0),
            body: .universe(1)
        )
        let sort = try checker.typeCheck(term: sigma)
        XCTAssertEqual(sort, .universe(2))
    }

    func testSigmaIntoPropIsImpredicative() throws {
        var checker = TypeChecker()
        let environment: [String: Term] = ["P": .prop]
        let sigma = Term.sigma(
            param: "x",
            type: .universe(0),
            body: .variable("P")
        )
        let sort = try checker.typeCheck(term: sigma, environment: environment)
        XCTAssertEqual(sort, .prop)
    }

    func testPairIntroductionAndProjections() throws {
        var checker = TypeChecker()
        let sigma = Term.sigma(
            param: "x",
            type: .universe(1),
            body: .universe(1)
        )
        let pair = Term.pair(fst: .universe(0), snd: .universe(0))
        let pairType = try checker.check(pair, against: sigma)
        XCTAssertEqual(pairType, sigma)

        let environment: [String: Term] = ["p": sigma]
        XCTAssertEqual(
            try checker.typeCheck(term: .projection(.variable("p"), index: 0), environment: environment),
            .universe(1)
        )
        XCTAssertEqual(
            try checker.typeCheck(term: .projection(.variable("p"), index: 1), environment: environment),
            .universe(1)
        )
    }

    func testDependentPairSecondProjection() throws {
        var checker = TypeChecker()
        // Σ(x : Type₁). x
        let sigma = Term.sigma(
            param: "x",
            type: .universe(1),
            body: .variable("x")
        )
        let environment: [String: Term] = ["p": sigma]
        XCTAssertEqual(
            try checker.typeCheck(term: .projection(.variable("p"), index: 1), environment: environment),
            .projection(.variable("p"), index: 0)
        )
    }

    func testProjectionBeta() throws {
        let pair = Term.pair(fst: .universe(0), snd: .universe(1))
        XCTAssertEqual(try Term.projection(pair, index: 0).reduced(), .universe(0))
        XCTAssertEqual(try Term.projection(pair, index: 1).reduced(), .universe(1))
    }

    func testSigmaEta() throws {
        let p = Term.variable("p")
        let eta = Term.pair(
            fst: .projection(p, index: 0),
            snd: .projection(p, index: 1)
        )
        let conversion = Conversion()
        XCTAssertTrue(try conversion.areDefinitionallyEqual(eta, p))
        XCTAssertTrue(try conversion.areDefinitionallyEqual(p, eta))
    }

    func testPairRequiresExpectedType() throws {
        var checker = TypeChecker()
        let pair = Term.pair(fst: .universe(0), snd: .universe(0))
        XCTAssertThrowsError(try checker.typeCheck(term: pair)) { error in
            guard case TypeError.cannotInferPair = error else {
                return XCTFail("expected cannotInferPair, got \(error)")
            }
        }
    }

    func testLargeEliminationFromPropSigmaRejected() throws {
        var checker = TypeChecker()
        let env: [String: Term] = [
            "P": .prop,
            "s": .sigma(param: "x", type: .universe(0), body: .variable("P")),
        ]
        let projected = Term.projection(.variable("s"), index: 0)
        XCTAssertThrowsError(try checker.typeCheck(term: projected, environment: env)) { error in
            guard case TypeError.largeElimination(inductive: "Sigma", _) = error else {
                return XCTFail("expected largeElimination, got \(error)")
            }
        }
    }

    func testPropComponentProjectionFromPropSigmaAllowed() throws {
        var checker = TypeChecker()
        let env: [String: Term] = [
            "P": .prop,
            "Q": .prop,
            "s": .sigma(param: "x", type: .variable("P"), body: .variable("Q")),
        ]
        let snd = Term.projection(.variable("s"), index: 1)
        XCTAssertEqual(try checker.typeCheck(term: snd, environment: env), .variable("Q"))
    }

    func testSigmaCumulativityIsCovariant() throws {
        var checker = TypeChecker()
        let upper = Term.sigma(param: "x", type: .universe(1), body: .universe(1))
        let pair = Term.pair(fst: .universe(0), snd: .universe(0))
        XCTAssertNoThrow(try checker.check(pair, against: upper))
    }
}
