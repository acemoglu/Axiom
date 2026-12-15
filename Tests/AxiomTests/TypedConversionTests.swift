import XCTest
@testable import Axiom

final class TypedConversionTests: XCTestCase {

    func testProofIrrelevanceEquatesDistinctProofs() throws {
        var checker = TypeChecker()
        let environment: [String: Term] = [
            "P": .prop,
            "h1": .variable("P"),
            "h2": .variable("P"),
        ]
        XCTAssertTrue(
            try checker.areConvertible(
                .variable("h1"),
                .variable("h2"),
                at: .variable("P"),
                environment: environment
            )
        )
    }

    func testProofIrrelevanceDoesNotEquateTypeInhabitants() throws {
        var checker = TypeChecker()
        let environment: [String: Term] = [
            "A": .universe(0),
            "a": .variable("A"),
            "b": .variable("A"),
        ]
        XCTAssertFalse(
            try checker.areConvertible(
                .variable("a"),
                .variable("b"),
                at: .variable("A"),
                environment: environment
            )
        )
    }

    func testTypedPiEtaExpandsAtFunctionType() throws {
        var checker = TypeChecker()
        let functionType = Term.pi(param: "x", type: .universe(0), body: .universe(0))
        let environment: [String: Term] = [
            "f": functionType,
        ]
        // Expansion path: compare f with itself by applying a fresh binder.
        // Contraction already equates λx. f x ≡ f; this checks the typed API accepts
        // convertibility at a Π type for a neutral function.
        XCTAssertTrue(
            try checker.areConvertible(
                .variable("f"),
                .variable("f"),
                at: functionType,
                environment: environment
            )
        )

        let etaLong = Term.abstraction(
            param: "x",
            type: .universe(0),
            body: .application(function: .variable("f"), argument: .variable("x"))
        )
        XCTAssertTrue(
            try checker.areConvertible(
                .variable("f"),
                etaLong,
                at: functionType,
                environment: environment
            )
        )
        XCTAssertTrue(
            try checker.areConvertible(
                etaLong,
                .variable("f"),
                at: functionType,
                environment: environment
            )
        )
    }

    func testTypedPiEtaDistinguishesDifferentFunctions() throws {
        var checker = TypeChecker()
        let functionType = Term.pi(param: "x", type: .universe(0), body: .universe(0))
        let environment: [String: Term] = [
            "f": functionType,
            "g": functionType,
        ]
        XCTAssertFalse(
            try checker.areConvertible(
                .variable("f"),
                .variable("g"),
                at: functionType,
                environment: environment
            )
        )
    }
}
