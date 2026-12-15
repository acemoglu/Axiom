// MARK: - Type errors

/// Failures emitted when a term cannot be assigned a type in CIC.
public enum TypeError: Error, Equatable, Sendable {

    case unboundVariable(String)

    case notAFunction(Term, Term)

    case expectedUniverse(Term, Term)

    case typeMismatch(expected: Term, actual: Term)

    case notInductive(Term, Term)

    case motiveMismatch(expected: Term, actual: Term)

    case emptyMatch

    case declarationUsedAsExpression(Term)

    case invalidConstructorTarget(expected: String, actual: Term)

    case nonStrictlyPositive(inductive: String, occurrence: Term)

    case unresolvedPositivityHole(String, inductive: String, occurrence: Term)

    case missingMatchCase(String)

    case unknownMatchConstructor(String)

    case matchArityMismatch(constructor: String, expected: Int, actual: Int)

    case unresolvedHole(String, in: Term)

    case unsupportedTermination(String)

    case unknownInductive(String)

    case inductiveNotClosed(String)

    case inductiveAlreadyClosed(String)

    /// An unclosed inductive is mentioned by this block and was left out of it.
    case incompleteMutualBlock(missing: String, referencedBy: String)

    case impredicativeQuantification(inductive: String, universeLevel: UniverseLevel, occurrence: Term)

    case invalidInductiveSort(String, Term)

    /// Constructor branch indices do not unify with the scrutinee's indices.
    case indexMismatch(constructor: String, expected: Term, actual: Term)

    /// `match` on an inductive in `Prop` whose motive lands in `Type`.
    case largeElimination(inductive: String, motive: Term)

    /// A non-axiom declaration inhabits a closed inductive that has no constructors.
    case inconsistentDeclaration(String, Term)

    /// Normalization exceeded the reduction fuel budget while checking this term.
    case reductionOutOfBounds(Term)

    /// A polymorphic declaration was applied to the wrong number of universe arguments.
    case universeArgumentMismatch(name: String, expected: Int, actual: Int)

    /// Projection or pair elimination expected a Σ type.
    case notASigma(Term, Term)

    /// A pair was used without an expected Σ type to check against.
    case cannotInferPair(Term)
}

/// Where the single parameter of an inductive occurs in a constructor.
private enum ParameterOccurrence {
    case absent
    case positive
    case negative
    case refused
}

/// Direction in which one parameter may lift. Both polarities at once stay invariant.
private enum SingleParameterVariance {
    case covariant
    case contravariant
    case invariant
}

private struct OpenedInductiveConstructor {
    var binders: [String]
    var domains: [Term]
    var arguments: [Term]
    var prefix: Int
}

// MARK: - Type checker

/// Type checker for CIC with **metavariable inference** via ``Unifier``.
public struct TypeChecker {

    /// Metavariable solutions accumulated during checking (*σ*).
    public var metavariables: [String: Term] = [:]
    public var declarations: DeclarationEnvironment
    public let conversion: Conversion
    public var reductionBudget = ReductionBudget()

    /// Assumed universe-level inequalities. Level variables only lift under these.
    public var universeConstraints = UniverseConstraints()

    /// Per-checker memo of WHNF results — keyed by ``Term/internID``. Cleared implicitly
    /// when the checker is dropped; avoids re-normalizing the same type (e.g. `Type₁`
    /// domains) hundreds of times along a deep application spine.
    private var normalizationCache: [Int32: Term] = [:]

    /// Full normal form for conversion checks — WHNF alone is not always enough to make
    /// definitionally-equal types syntactically identical (δ-unfolding, deep β-chains).
    private let comparisonConversion = Conversion(strategy: .normalForm)
    private var comparisonNormalizationCache: [Int32: Term] = [:]

    /// Ambient locals for the active `typeCheck` frame — used by typed convertibility
    /// (Π-η expansion and proof irrelevance) when structural equality fails.
    private var typingEnvironment: [String: Term] = [:]

    /// Re-entrancy guard: typed fallback may `typeCheck` either side, which must not
    /// re-enter the same fallback and loop.
    private var typedConvertibilityDepth = 0

    public init(
        declarations: DeclarationEnvironment = DeclarationEnvironment(),
        conversion: Conversion = Conversion(strategy: .weakHeadNormalForm)
    ) {
        self.declarations = declarations
        self.conversion = conversion
    }

    /// Infers *Γ ⊢ t : T*, solving holes through unification.
    public mutating func typeCheck(
        term: Term,
        environment: [String: Term] = [:]
    ) throws -> Term {
        try typeCheck(term: term, environment: environment, expectedType: nil)
    }

    /// Checks *Γ ⊢ t : T* against an expected type (needed for ``Term/Kind/pair`` and
    /// guided λ checking).
    public mutating func check(
        _ term: Term,
        against expectedType: Term,
        environment: [String: Term] = [:]
    ) throws -> Term {
        try typeCheck(term: term, environment: environment, expectedType: expectedType)
    }

    /// Memoizes pure inference (`expectedType == nil`) for context-independent terms
    /// (``Term/isGloballyCacheable``) in ``GlobalTypeCache``. Re-checking the same closed
    /// obligation is O(1) after the first check. Non-cacheable terms are never stored.
    private mutating func typeCheck(
        term: Term,
        environment: [String: Term],
        expectedType: Term?
    ) throws -> Term {
        if expectedType == nil, let cached = GlobalTypeCache.shared.lookup(term) {
            return cached
        }
        let result = try typeCheckUncached(term: term, environment: environment, expectedType: expectedType)
        if expectedType == nil {
            GlobalTypeCache.shared.store(term, type: result)
        }
        return result
    }

    private mutating func typeCheckUncached(
        term: Term,
        environment: [String: Term],
        expectedType: Term?
    ) throws -> Term {
        let previousEnvironment = typingEnvironment
        typingEnvironment = environment
        defer { typingEnvironment = previousEnvironment }
        switch term.kind {
        case .variable(let name):
            if let localType = environment[name] {
                return instantiateHoles(in: localType)
            }
            if let declaration = declarations.lookup(name) {
                return try typeOfDeclaration(declaration, levels: identityLevels(for: declaration))
            }
            if let declaration = declarations.lookup(resolvingQualifiedName: name) {
                return try typeOfDeclaration(declaration, levels: identityLevels(for: declaration))
            }
            throw TypeError.unboundVariable(name)

        case .constant(let name, let levels):
            if let declaration = declarations.lookup(name) {
                return try typeOfDeclaration(declaration, levels: levels)
            }
            if let declaration = declarations.lookup(resolvingQualifiedName: name) {
                return try typeOfDeclaration(declaration, levels: levels)
            }
            throw TypeError.unboundVariable(name)

        case .boundVariable:
            // Every binder we descend into is opened (see the `.pi`/`.abstraction` cases
            // below) before its body is ever handed to `typeCheck` again, so a properly
            // built term never reaches here with a "loose" bound variable.
            throw TypeError.unboundVariable("<bound>")

        case .hole(let name):
            if let solution = metavariables[name] {
                return instantiateHoles(in: solution)
            }
            return .hole(name)

        case .prop:
            return .universe(1)

        case .universe(let level):
            return .universe(level.successor)

        case .pi(let param, let domain, let rawCodomain):
            var usedNames = Set(environment.keys)
            let name = freshenBinderHint(param, used: &usedNames)
            let codomain = rawCodomain.instantiated(with: .variable(name))
            let domainType = try typeCheck(term: domain, environment: environment)
            try expectDomainSort(of: domain, inferredType: domainType)
            var extended = environment
            extended[name] = domain
            let codomainType = try typeCheck(term: codomain, environment: extended)
            if case .prop = codomainType.kind {
                return .prop
            }
            let j = try expectUniverseLevel(of: codomain, inferredType: codomainType)
            if case .prop = domainType.kind {
                return .universe(j)
            }
            let i = try expectUniverseLevel(of: domain, inferredType: domainType)
            return .universe(UniverseLevel.join(i, j))

        case .sigma(let param, let domain, let rawCodomain):
            var usedNames = Set(environment.keys)
            let name = freshenBinderHint(param, used: &usedNames)
            let codomain = rawCodomain.instantiated(with: .variable(name))
            let domainType = try typeCheck(term: domain, environment: environment)
            try expectDomainSort(of: domain, inferredType: domainType)
            var extended = environment
            extended[name] = domain
            let codomainType = try typeCheck(term: codomain, environment: extended)
            if case .prop = codomainType.kind {
                return .prop
            }
            let j = try expectUniverseLevel(of: codomain, inferredType: codomainType)
            if case .prop = domainType.kind {
                return .universe(j)
            }
            let i = try expectUniverseLevel(of: domain, inferredType: domainType)
            return .universe(UniverseLevel.join(i, j))

        case .pair(let fst, let snd):
            guard let expected = expectedType else {
                throw TypeError.cannotInferPair(term)
            }
            let normalizedExpected = try normalizeForChecking(expected)
            guard case .sigma(_, let domain, let rawCodomain) = normalizedExpected.kind else {
                throw TypeError.notASigma(term, normalizedExpected)
            }
            let fstType = try typeCheck(term: fst, environment: environment, expectedType: domain)
            try ensureSubtype(expected: domain, actual: fstType)
            let sndExpected = rawCodomain.instantiated(with: fst)
            let sndType = try typeCheck(term: snd, environment: environment, expectedType: sndExpected)
            try ensureSubtype(expected: sndExpected, actual: sndType)
            return normalizedExpected

        case .projection(let projected, let index):
            guard index == 0 || index == 1 else {
                throw TypeError.notASigma(term, .hole("<projection-index>"))
            }
            let projectedType = try typeCheck(term: projected, environment: environment, expectedType: nil)
            let normalizedProjectedType = try normalizeForChecking(projectedType)
            guard case .sigma(_, let domain, let rawCodomain) = normalizedProjectedType.kind else {
                throw TypeError.notASigma(term, normalizedProjectedType)
            }
            let sigmaSort = try typeCheck(term: normalizedProjectedType, environment: environment)
            let resultType: Term
            if index == 0 {
                resultType = domain
            } else {
                resultType = rawCodomain.instantiated(with: .projection(projected, index: 0))
            }
            if case .prop = sigmaSort.kind {
                let componentSort = try typeCheck(term: resultType, environment: environment)
                guard case .prop = componentSort.kind else {
                    throw TypeError.largeElimination(inductive: "Sigma", motive: resultType)
                }
            }
            return resultType

        case .abstraction(let param, let paramType, let rawBody):
            if expectedType == nil {
                return try typeCheckAbstractionSpine(term: term, environment: environment)
            }
            var usedNames = Set(environment.keys)
            let name = freshenBinderHint(param, used: &usedNames)
            let body = rawBody.instantiated(with: .variable(name))
            let resolvedParamType = resolvePatternType(paramType, name: name, environment: environment)
            if resolvedParamType.freeMetavariables.isEmpty {
                let domainSort = try typeCheck(term: resolvedParamType, environment: environment)
                try expectDomainSort(of: resolvedParamType, inferredType: domainSort)
            }
            var extended = environment
            extended[name] = resolvedParamType
            let bodyExpected = try expectedType.flatMap {
                try peelExpectedAbstractionBody($0, param: name, paramType: resolvedParamType)
            }
            let bodyType = try typeCheck(
                term: body,
                environment: extended,
                expectedType: bodyExpected
            )
            return .pi(param: name, type: resolvedParamType, body: bodyType)

        case .application(let function, let argument):
            if function.role == .declaration || argument.role == .declaration {
                throw TypeError.declarationUsedAsExpression(term)
            }
            return try typeCheckApplicationSpine(term: term, environment: environment)

        case .localLet(let hint, let declaredType, let value, let rawBody):
            var usedNames = Set(environment.keys)
            let name = freshenBinderHint(hint, used: &usedNames)
            if declaredType.freeMetavariables.isEmpty {
                let domainSort = try typeCheck(term: declaredType, environment: environment)
                _ = try expectUniverseLevel(of: declaredType, inferredType: domainSort)
            }
            let valueType = try typeCheck(term: value, environment: environment)
            try ensureSubtype(expected: declaredType, actual: valueType)
            let body = rawBody.instantiated(with: .variable(name))
            var extended = environment
            extended[name] = declaredType
            let bodyType = try typeCheck(term: body, environment: extended, expectedType: nil)
            return bodyType.substituting(name: name, with: value)

        case .match(let scrutinee, let motive, let cases):
            let scrutineeType = try typeCheck(
                term: scrutinee,
                environment: environment,
                expectedType: nil
            )
            guard let eliminationTarget = try eliminationTarget(of: scrutineeType) else {
                throw TypeError.notInductive(scrutinee, scrutineeType)
            }
            let inductiveName = eliminationTarget.name
            let scrutineeIndices = eliminationTarget.indices
            guard declarations.isInductiveClosed(inductiveName) else {
                throw TypeError.inductiveNotClosed(inductiveName)
            }
            let normalizedScrutineeType = try normalizeForChecking(scrutineeType)
            let motiveType = try typeCheck(term: motive, environment: environment)
            let normalizedMotiveType = try normalizeForChecking(motiveType)
            guard case .pi(let motiveParam, let motiveDomain, let rawMotiveCodomain) = normalizedMotiveType.kind else {
                throw TypeError.motiveMismatch(expected: normalizedScrutineeType, actual: motiveType)
            }
            let motiveCodomain = rawMotiveCodomain.instantiated(with: .variable(motiveParam))
            try ensureConvertible(expected: motiveDomain, actual: normalizedScrutineeType)
            var motiveEnvironment = environment
            motiveEnvironment[motiveParam] = motiveDomain
            let codomainSort = try typeCheck(
                term: motiveCodomain,
                environment: motiveEnvironment
            )
            let resultInhabitsProp: Bool
            switch motiveCodomain.kind {
            case .prop:
                resultInhabitsProp = true
            default:
                if case .prop = codomainSort.kind {
                    resultInhabitsProp = true
                } else {
                    resultInhabitsProp = false
                }
            }
            if resultInhabitsProp == false {
                _ = try expectUniverseLevel(of: motiveCodomain, inferredType: codomainSort)
                if case .prop = try inductiveSort(for: inductiveName) {
                    let permitted = try permitsLargeEliminationFromProp(
                        inductiveName,
                        environment: environment
                    )
                    if permitted == false {
                        throw TypeError.largeElimination(
                            inductive: inductiveName,
                            motive: motiveCodomain
                        )
                    }
                }
            }
            let constructorNames = allConstructors(for: inductiveName)
            if constructorNames.isEmpty {
                for spuriousCase in cases.keys.sorted() {
                    throw TypeError.unknownMatchConstructor(spuriousCase)
                }
                return instantiateHoles(
                    in: Term.application(function: motive, argument: scrutinee)
                )
            }
            guard !cases.isEmpty else {
                throw TypeError.emptyMatch
            }
            for missing in constructorNames where cases[missing] == nil {
                throw TypeError.missingMatchCase(missing)
            }
            let caseNames = cases.keys.sorted()
            for constructorName in caseNames {
                guard let branch = cases[constructorName] else { continue }
                guard let constructor = lookupMatchConstructor(
                    constructorName,
                    inductiveName: inductiveName
                ) else {
                    throw TypeError.unknownMatchConstructor(constructorName)
                }
                guard constructorReturnsInductive(constructor.type, inductiveName: inductiveName) else {
                    throw TypeError.invalidConstructorTarget(
                        expected: inductiveName,
                        actual: constructor.type
                    )
                }
                let expectedArity = peelPiParams(from: constructor.type).count
                let actualArity = lambdaArity(of: branch)
                guard expectedArity == actualArity else {
                    throw TypeError.matchArityMismatch(
                        constructor: constructorName,
                        expected: expectedArity,
                        actual: actualArity
                    )
                }
                let (expectedBranchType, branchEnvironment) = try expectedMatchBranchType(
                    constructorName: constructorName,
                    inductiveName: inductiveName,
                    constructorType: constructor.type,
                    branch: branch,
                    scrutinee: scrutinee,
                    scrutineeIndices: scrutineeIndices,
                    motive: motive,
                    environment: environment
                )
                if peelPiParams(from: constructor.type).isEmpty {
                    try checkTermMatchesType(
                        branch,
                        expected: expectedBranchType,
                        environment: branchEnvironment
                    )
                } else {
                    let branchType = try typeCheck(
                        term: branch,
                        environment: branchEnvironment,
                        expectedType: expectedBranchType
                    )
                    try ensureSubtype(expected: expectedBranchType, actual: branchType)
                }
            }
            return instantiateHoles(
                in: Term.application(function: motive, argument: scrutinee)
            )

        case .inductive, .constructor:
            throw TypeError.declarationUsedAsExpression(term)
        }
    }

    /// Type-checks a top-level declaration's type and optional value against that type.
    public mutating func checkDeclaration(_ declaration: Declaration) throws {
        switch declaration.kind {
        case .inductive:
            _ = try typeCheck(term: declaration.type)

        case .constructor:
            _ = try typeCheck(term: declaration.type)
            guard let inductiveName = inductiveName(inConstructorType: declaration.type) else {
                throw TypeError.invalidConstructorTarget(
                    expected: "<inductive>",
                    actual: declaration.type
                )
            }
            guard constructorReturnsInductive(declaration.type, inductiveName: inductiveName) else {
                throw TypeError.invalidConstructorTarget(
                    expected: inductiveName,
                    actual: declaration.type
                )
            }
            try checkConstructorRegistration(
                inductiveName: inductiveName,
                constructorType: declaration.type
            )

        case .axiom:
            _ = try typeCheck(term: declaration.type)
            try rejectUnresolvedTermHoles(in: declaration.type)
            try registerDeclaration(declaration)
            return

        default:
            do {
                try declarations.ensureConsistent(declaration)
            } catch let DeclarationEnvironmentError.inconsistentDeclaration(name, type) {
                throw TypeError.inconsistentDeclaration(name, type)
            }
            _ = try typeCheck(term: declaration.type)
            if requiresFullyResolvedTerms(declaration.kind) {
                try rejectUnresolvedTermHoles(in: declaration.type)
            }
        }

        guard let value = declaration.value else {
            try registerDeclaration(declaration)
            return
        }

        if declaration.kind == .definition || declaration.kind == .theorem || declaration.kind == .constant {
            do {
                try TerminationChecker().checkClusterTermination(
                    newName: declaration.name,
                    newValue: value,
                    existingDeclarations: declarations.allDeclarations
                )
            } catch let TerminationError.recursionNotOnMatch(name) {
                throw TypeError.unsupportedTermination(name)
            } catch let TerminationError.recursionNotOnSmallerArgument(name, _) {
                throw TypeError.unsupportedTermination(name)
            } catch let TerminationError.unsupportedRecursion(name) {
                throw TypeError.unsupportedTermination(name)
            }
        }

        let valueType = try typeCheck(
            term: value,
            environment: recursiveCheckEnvironment(for: declaration),
            expectedType: declaration.type
        )
        if requiresFullyResolvedTerms(declaration.kind) {
            try rejectUnresolvedTermHoles(in: value)
        }
        try ensureSubtype(expected: declaration.type, actual: valueType, solvingHoles: false)
        try registerDeclaration(declaration)
    }

    /// Verifies *⊢ term : expected* by inference followed by conversion, unifying holes when needed.
    public mutating func checkTermMatchesType(
        _ term: Term,
        expected: Term,
        environment: [String: Term] = [:]
    ) throws {
        let actual = try typeCheck(term: term, environment: environment)
        try ensureSubtype(expected: expected, actual: actual)
    }

    /// Convenience: type-check with a fresh checker and return an instantiated type.
    public static func typeCheck(
        term: Term,
        declarations: DeclarationEnvironment = DeclarationEnvironment(),
        environment: [String: Term] = [:]
    ) throws -> Term {
        var checker = TypeChecker(declarations: declarations)
        let raw = try checker.typeCheck(term: term, environment: environment)
        return checker.instantiateHoles(in: raw)
    }

    /// Replaces solved ``Term/hole`` nodes with their values in ``metavariables``.
    public func instantiateHoles(in term: Term) -> Term {
        var visited: Set<String> = []
        return instantiateHoles(in: term, visited: &visited)
    }

    private func instantiateHoles(in term: Term, visited: inout Set<String>) -> Term {
        switch term.kind {
        case .hole(let name):
            if visited.contains(name) {
                return term
            }
            guard let solution = metavariables[name] else {
                return term
            }
            visited.insert(name)
            defer { visited.remove(name) }
            return instantiateHoles(in: solution, visited: &visited)

        case .variable, .constant, .boundVariable, .universe, .prop:
            return term

        case .pi(let hint, let type, let body):
            return .rawPi(
                hint: hint,
                type: instantiateHoles(in: type, visited: &visited),
                body: instantiateHoles(in: body, visited: &visited)
            )

        case .sigma(let hint, let type, let body):
            return .rawSigma(
                hint: hint,
                type: instantiateHoles(in: type, visited: &visited),
                body: instantiateHoles(in: body, visited: &visited)
            )

        case .abstraction(let hint, let type, let body):
            return .rawAbstraction(
                hint: hint,
                type: instantiateHoles(in: type, visited: &visited),
                body: instantiateHoles(in: body, visited: &visited)
            )

        case .pair(let fst, let snd):
            return .pair(
                fst: instantiateHoles(in: fst, visited: &visited),
                snd: instantiateHoles(in: snd, visited: &visited)
            )

        case .projection(let projected, let index):
            return .projection(
                instantiateHoles(in: projected, visited: &visited),
                index: index
            )

        case .localLet(let hint, let type, let value, let body):
            return .rawLocalLet(
                hint: hint,
                type: instantiateHoles(in: type, visited: &visited),
                value: instantiateHoles(in: value, visited: &visited),
                body: instantiateHoles(in: body, visited: &visited)
            )

        case .application(let function, let argument):
            return .application(
                function: instantiateHoles(in: function, visited: &visited),
                argument: instantiateHoles(in: argument, visited: &visited)
            )

        case .inductive(let name, let type):
            return .inductive(name: name, type: instantiateHoles(in: type, visited: &visited))

        case .constructor(let name, let inductiveName, let type):
            return .constructor(
                name: name,
                inductiveName: inductiveName,
                type: instantiateHoles(in: type, visited: &visited)
            )

        case .match(let scrutinee, let motive, let cases):
            return .match(
                scrutinee: instantiateHoles(in: scrutinee, visited: &visited),
                motive: instantiateHoles(in: motive, visited: &visited),
                cases: cases.mapValues { instantiateHoles(in: $0, visited: &visited) }
            )
        }
    }

    /// Type-checks `λx₀. λx₁. … body` in one pass: peel the binder spine, open every de
    /// Bruijn index to its surface `hint` at once, check `body` once, then re-wrap Π types.
    private mutating func typeCheckAbstractionSpine(
        term: Term,
        environment: [String: Term]
    ) throws -> Term {
        var params: [(hint: String, type: Term)] = []
        var extended = environment
        var usedNames = Set(environment.keys)
        var rawBody = term

        while case .abstraction(let hint, let rawParamType, let body) = rawBody.kind {
            let name = freshenBinderHint(hint, used: &usedNames)
            let paramType = openDeBruijn(rawParamType, binderCount: params.count, hints: params.map(\.hint))
            let resolvedType = resolvePatternType(paramType, name: name, environment: extended)
            if resolvedType.freeMetavariables.isEmpty {
                let domainSort = try typeCheck(term: resolvedType, environment: extended)
                try expectDomainSort(of: resolvedType, inferredType: domainSort)
            }
            params.append((name, resolvedType))
            extended[name] = resolvedType
            rawBody = body
        }

        let openedBody = openDeBruijn(rawBody, binderCount: params.count, hints: params.map(\.hint))
        var resultType = try typeCheck(term: openedBody, environment: extended, expectedType: nil)
        for param in params.reversed() {
            resultType = .pi(param: param.hint, type: param.type, body: resultType)
        }
        return resultType
    }

    /// Maps de Bruijn indices introduced by a peeled abstraction spine to named variables.
    private func openDeBruijn(_ term: Term, binderCount: Int, hints: [String], offset: Int = 0) -> Term {
        switch term.kind {
        case .boundVariable(let index):
            let relative = index - offset
            guard relative >= 0, relative < binderCount else { return term }
            return .variable(hints[binderCount - 1 - relative])
        case .variable, .constant, .hole, .universe, .prop:
            return term
        case .application(let function, let argument):
            return .application(
                function: openDeBruijn(function, binderCount: binderCount, hints: hints, offset: offset),
                argument: openDeBruijn(argument, binderCount: binderCount, hints: hints, offset: offset)
            )
        case .pi(let hint, let type, let body):
            return .rawPi(
                hint: hint,
                type: openDeBruijn(type, binderCount: binderCount, hints: hints, offset: offset),
                body: openDeBruijn(body, binderCount: binderCount, hints: hints, offset: offset + 1)
            )
        case .sigma(let hint, let type, let body):
            return .rawSigma(
                hint: hint,
                type: openDeBruijn(type, binderCount: binderCount, hints: hints, offset: offset),
                body: openDeBruijn(body, binderCount: binderCount, hints: hints, offset: offset + 1)
            )
        case .abstraction(let hint, let type, let body):
            return .rawAbstraction(
                hint: hint,
                type: openDeBruijn(type, binderCount: binderCount, hints: hints, offset: offset),
                body: openDeBruijn(body, binderCount: binderCount, hints: hints, offset: offset + 1)
            )
        case .pair(let fst, let snd):
            return .pair(
                fst: openDeBruijn(fst, binderCount: binderCount, hints: hints, offset: offset),
                snd: openDeBruijn(snd, binderCount: binderCount, hints: hints, offset: offset)
            )
        case .projection(let projected, let index):
            return .projection(
                openDeBruijn(projected, binderCount: binderCount, hints: hints, offset: offset),
                index: index
            )
        case .localLet(let hint, let type, let value, let body):
            return .rawLocalLet(
                hint: hint,
                type: openDeBruijn(type, binderCount: binderCount, hints: hints, offset: offset),
                value: openDeBruijn(value, binderCount: binderCount, hints: hints, offset: offset),
                body: openDeBruijn(body, binderCount: binderCount, hints: hints, offset: offset + 1)
            )
        case .inductive(let name, let type):
            return .inductive(
                name: name,
                type: openDeBruijn(type, binderCount: binderCount, hints: hints, offset: offset)
            )
        case .constructor(let name, let inductiveName, let type):
            return .constructor(
                name: name,
                inductiveName: inductiveName,
                type: openDeBruijn(type, binderCount: binderCount, hints: hints, offset: offset)
            )
        case .match(let scrutinee, let motive, let cases):
            return .match(
                scrutinee: openDeBruijn(scrutinee, binderCount: binderCount, hints: hints, offset: offset),
                motive: openDeBruijn(motive, binderCount: binderCount, hints: hints, offset: offset),
                cases: cases.mapValues {
                    openDeBruijn($0, binderCount: binderCount, hints: hints, offset: offset)
                }
            )
        }
    }

    /// Type-checks a left-associated application spine `(((f a₀) a₁) … aₙ)` in O(n)
    /// applications without re-entering `typeCheck` on each intermediate `f aᵢ` node.
    /// The recursive formulation re-dispatched inference on every prefix; this peels the
    /// spine once, checks `f` once, then iteratively applies Π-elimination.
    private mutating func typeCheckApplicationSpine(
        term: Term,
        environment: [String: Term]
    ) throws -> Term {
        var arguments: [Term] = []
        var function = term
        while case .application(let fn, let arg) = function.kind {
            arguments.append(arg)
            function = fn
        }
        arguments.reverse()

        var functionType = try typeCheck(term: function, environment: environment, expectedType: nil)
        for argument in arguments {
            functionType = try applyFunctionType(
                functionType,
                argument: argument,
                environment: environment,
                blame: term
            )
        }
        return functionType
    }

    /// Π-elimination step: given `Γ ⊢ f : Π(x:A).B` and argument `a`, returns `B[x:=a]`.
    private mutating func applyFunctionType(
        _ functionType: Term,
        argument: Term,
        environment: [String: Term],
        blame: Term
    ) throws -> Term {
        let reducedFunctionType = try piHeadIfNeeded(functionType)
        guard case .pi(_, let domain, let rawCodomain) = reducedFunctionType.kind else {
            throw TypeError.notAFunction(blame, functionType)
        }
        let argumentType = try typeCheck(term: argument, environment: environment, expectedType: nil)
        try ensureSubtype(expected: domain, actual: argumentType)
        // Non-dependent Π: when the codomain mentions no bound variables, the parameter
        // being applied is unused in the return type — peel the outer Π by taking `body`
        // directly instead of walking the full instantiate spine (O(1) vs O(depth)).
        let resultType: Term
        if TermArena.shared.hasBoundVariables(for: rawCodomain.internID) {
            resultType = rawCodomain.instantiated(with: argument)
        } else {
            resultType = rawCodomain
        }
        return instantiateHoles(in: resultType)
    }

    /// Returns `term` when it is already headed by Π; otherwise weak-head-normalizes once.
    private mutating func piHeadIfNeeded(_ term: Term) throws -> Term {
        if case .pi = term.kind { return term }
        return try normalizeForChecking(term)
    }

    /// Expected type may be a higher universe than the inferred type, including
    /// under a Π codomain or a single covariant inductive parameter. This is not definitional equality.
    private mutating func ensureSubtype(
        expected: Term,
        actual: Term,
        solvingHoles: Bool = true
    ) throws {
        do {
            if solvingHoles {
                try ensureConvertibleOrInfer(expected: expected, actual: actual)
            } else {
                try ensureConvertible(expected: expected, actual: actual)
            }
        } catch let TypeError.typeMismatch {
            let accepted = try cumulativelySubsumes(subtype: actual, supertype: expected)
            guard accepted else {
                throw TypeError.typeMismatch(expected: expected, actual: actual)
            }
        }
    }

    /// `Type_ℓ ≤ Type_κ` when the level constraint set proves `ℓ ≤ κ`, lifted through Π.
    /// Domains are contravariant and codomains are covariant.
    /// Each parameter of a closed inductive lifts on its own. Positive gives `List A ≤ List B`
    /// and `Pair A B ≤ Pair A' B'`. Negative gives `Pred B ≤ Pred A`. A closed foreign
    /// inductive composes (`Wrap` storing `List A` stays covariant). Mutual blocks solve
    /// variance together (`Tree`/`Forest`). Indices, and a parameter that occurs both ways,
    /// stay on definitional equality. This is not definitional equality.
    private mutating func cumulativelySubsumes(subtype: Term, supertype: Term) throws -> Bool {
        let lower = try normalizedForComparison(subtype)
        let upper = try normalizedForComparison(supertype)
        if lower == upper { return true }
        if conversion.areDefinitionallyEqualAssumingNormalized(lower, upper) { return true }
        if case .universe(let i) = lower.kind, case .universe(let j) = upper.kind {
            return universeConstraints.lessOrEqual(i, j)
        }
        if case .pi(_, let domain, let body) = lower.kind,
           case .pi(_, let expectedDomain, let expectedBody) = upper.kind {
            let domainAccepted = try cumulativelySubsumes(subtype: expectedDomain, supertype: domain)
            guard domainAccepted else { return false }
            return try cumulativelySubsumes(subtype: body, supertype: expectedBody)
        }
        if case .sigma(_, let domain, let body) = lower.kind,
           case .sigma(_, let expectedDomain, let expectedBody) = upper.kind {
            let domainAccepted = try cumulativelySubsumes(subtype: domain, supertype: expectedDomain)
            guard domainAccepted else { return false }
            return try cumulativelySubsumes(subtype: body, supertype: expectedBody)
        }
        return try singleParameterSubsumes(lower, upper)
    }

    /// Each parameter lifts by its own variance. Arguments past that prefix are indices.
    private mutating func singleParameterSubsumes(_ lower: Term, _ upper: Term) throws -> Bool {
        guard let lowerApp = closedInductiveApplication(lower),
              let upperApp = closedInductiveApplication(upper),
              lowerApp.name == upperApp.name,
              lowerApp.arguments.count == upperApp.arguments.count,
              let declaration = declarations.lookup(lowerApp.name),
              leadingPiCount(declaration.type) == lowerApp.arguments.count,
              let variances = parameterVariances(of: lowerApp.name),
              variances.count <= lowerApp.arguments.count
        else { return false }
        for index in lowerApp.arguments.indices {
            let lowerArgument = lowerApp.arguments[index]
            let upperArgument = upperApp.arguments[index]
            if index < variances.count {
                switch variances[index] {
                case .covariant:
                    guard try cumulativelySubsumes(subtype: lowerArgument, supertype: upperArgument) else {
                        return false
                    }
                case .contravariant:
                    guard try cumulativelySubsumes(subtype: upperArgument, supertype: lowerArgument) else {
                        return false
                    }
                case .invariant:
                    guard try definitionallyEqual(lowerArgument, upperArgument) else { return false }
                }
            } else {
                guard try definitionallyEqual(lowerArgument, upperArgument) else { return false }
            }
        }
        return true
    }

    /// Definitional equality of index arguments. No cumulativity.
    private mutating func definitionallyEqual(_ left: Term, _ right: Term) throws -> Bool {
        if left == right { return true }
        let normalizedLeft = try normalizedForComparison(left)
        let normalizedRight = try normalizedForComparison(right)
        if conversion.areDefinitionallyEqualAssumingNormalized(normalizedLeft, normalizedRight) {
            return true
        }
        return try typedConvertibilityFallback(normalizedLeft, normalizedRight)
    }

    /// Typed convertibility at an explicit type: proof irrelevance in `Prop` and Π-η expansion.
    public mutating func areConvertible(
        _ left: Term,
        _ right: Term,
        at type: Term,
        environment: [String: Term] = [:]
    ) throws -> Bool {
        let previousEnvironment = typingEnvironment
        typingEnvironment = environment
        defer { typingEnvironment = previousEnvironment }
        if left == right { return true }
        let normalizedLeft = try normalizedForComparison(left)
        let normalizedRight = try normalizedForComparison(right)
        if conversion.areDefinitionallyEqualAssumingNormalized(normalizedLeft, normalizedRight) {
            return true
        }
        return try areConvertibleTyped(
            normalizedLeft,
            normalizedRight,
            at: type,
            environment: environment
        )
    }

    private func closedInductiveApplication(_ term: Term) -> (name: String, arguments: [Term])? {
        let (head, arguments) = InductiveFamily.peelApplicationSpine(term)
        guard let rawName = InductiveFamily.eliminationHeadName(head),
              let declaration = declarations.lookup(rawName)
                ?? declarations.lookup(resolvingQualifiedName: rawName),
              declaration.kind == .inductive,
              declarations.isInductiveClosed(declaration.name)
        else { return nil }
        return (declaration.name, arguments)
    }

    /// One variance per parameter, in order. A parameter with no single polarity is invariant.
    ///
    /// Mutual blocks are solved together: start optimistic (all covariant), rescan with the
    /// current estimates until the assignment stabilizes. Closed inductives outside the block
    /// still compose through their finished variances.
    private func parameterVariances(
        of name: String,
        visiting: Set<String> = []
    ) -> [SingleParameterVariance]? {
        let block = declarations.mutualBlock(containing: name)
        if block.count > 1 {
            return mutualBlockVariances(block)?[name]
        }
        return computeParameterVariances(
            of: name,
            visiting: visiting,
            mutualEstimates: nil
        )
    }

    /// Fixpoint over a mutual block. Optimistic start; tighten when occurrences refuse.
    private func mutualBlockVariances(
        _ block: Set<String>
    ) -> [String: [SingleParameterVariance]]? {
        var estimates: [String: [SingleParameterVariance]] = [:]
        for inductiveName in block {
            guard let declaration = declarations.lookup(inductiveName),
                  declaration.kind == .inductive
            else { return nil }
            let prefix = mutualParameterCount(of: inductiveName) ?? 0
            estimates[inductiveName] = Array(repeating: .covariant, count: prefix)
        }
        let ordered = block.sorted()
        for _ in 0..<block.count * 4 + 4 {
            var next = estimates
            var changed = false
            for inductiveName in ordered {
                guard let computed = computeParameterVariances(
                    of: inductiveName,
                    visiting: block,
                    mutualEstimates: estimates
                ) else { return nil }
                if next[inductiveName] != computed {
                    next[inductiveName] = computed
                    changed = true
                }
            }
            estimates = next
            if !changed { return estimates }
        }
        return estimates
    }

    private func mutualParameterCount(of name: String) -> Int? {
        guard let declaration = declarations.lookup(name),
              declaration.kind == .inductive
        else { return nil }
        let arity = leadingPiCount(declaration.type)
        let constructors = declarations.constructors(for: name)
        guard !constructors.isEmpty else { return 0 }
        let opened = constructors.compactMap {
            openConstructor($0.type, inductiveName: name, arity: arity)
        }
        guard opened.count == constructors.count else { return nil }
        return opened.map(\.prefix).min() ?? 0
    }

    private func computeParameterVariances(
        of name: String,
        visiting: Set<String>,
        mutualEstimates: [String: [SingleParameterVariance]]?
    ) -> [SingleParameterVariance]? {
        if mutualEstimates == nil, visiting.contains(name) { return nil }
        guard let declaration = declarations.lookup(name),
              declaration.kind == .inductive
        else { return nil }
        let arity = leadingPiCount(declaration.type)
        let constructors = declarations.constructors(for: name)
        guard !constructors.isEmpty else { return [] }
        let opened = constructors.compactMap {
            openConstructor($0.type, inductiveName: name, arity: arity)
        }
        guard opened.count == constructors.count else { return nil }
        let prefix = opened.map(\.prefix).min() ?? 0
        var nextVisiting = visiting
        nextVisiting.insert(name)
        var uses = Array(repeating: ParameterOccurrence.absent, count: prefix)
        for constructor in opened {
            let parameters = Array(constructor.binders.prefix(prefix))
            for index in parameters.indices {
                if case .refused = uses[index] { continue }
                let parameter = parameters[index]
                if constructor.arguments.dropFirst(prefix).contains(where: {
                    $0.freeVariables.contains(parameter)
                }) {
                    uses[index] = .refused
                    continue
                }
                for domain in constructor.domains.dropFirst(prefix) {
                    uses[index] = merge(
                        uses[index],
                        scanning(
                            parameter,
                            parameters: parameters,
                            in: domain,
                            positive: true,
                            inductiveName: name,
                            visiting: nextVisiting,
                            mutualEstimates: mutualEstimates
                        )
                    )
                }
            }
        }
        return uses.map { use in
            switch use {
            case .positive:
                return .covariant
            case .negative:
                return .contravariant
            case .absent, .refused:
                return .invariant
            }
        }
    }

    private func leadingPiCount(_ type: Term) -> Int {
        var count = 0
        var current = type
        while case .pi(_, _, let body) = current.kind {
            count += 1
            current = body
        }
        return count
    }

    /// Binders, their domains, the return arguments, and how long a prefix is passed through.
    private func openConstructor(
        _ constructorType: Term,
        inductiveName: String,
        arity: Int
    ) -> OpenedInductiveConstructor? {
        var used: Set<String> = []
        var binders: [String] = []
        var domains: [Term] = []
        var current = constructorType
        while case .pi(let hint, let domain, let body) = current.kind {
            let name = freshBinder(hint, used: &used)
            binders.append(name)
            domains.append(domain)
            current = body.instantiated(with: .variable(name))
        }
        let (head, arguments) = InductiveFamily.peelApplicationSpine(current)
        guard inductiveHead(head, equals: inductiveName), arguments.count == arity else { return nil }
        var prefix = 0
        while prefix < binders.count, prefix < arity {
            guard case .variable(let name) = arguments[prefix].kind, name == binders[prefix] else { break }
            prefix += 1
        }
        return OpenedInductiveConstructor(
            binders: binders,
            domains: domains,
            arguments: arguments,
            prefix: prefix
        )
    }

    private func scanning(
        _ parameter: String,
        parameters: [String],
        in term: Term,
        positive: Bool,
        inductiveName: String,
        visiting: Set<String>,
        mutualEstimates: [String: [SingleParameterVariance]]?
    ) -> ParameterOccurrence {
        switch term.kind {
        case .variable(let name):
            guard name == parameter else { return .absent }
            return positive ? .positive : .negative
        case .pi(let hint, let domain, let body):
            let domainUse = scanning(
                parameter,
                parameters: parameters,
                in: domain,
                positive: !positive,
                inductiveName: inductiveName,
                visiting: visiting,
                mutualEstimates: mutualEstimates
            )
            var used = term.freeVariables
            used.insert(parameter)
            let name = freshBinder(hint, used: &used)
            let bodyUse = scanning(
                parameter,
                parameters: parameters,
                in: body.instantiated(with: .variable(name)),
                positive: positive,
                inductiveName: inductiveName,
                visiting: visiting,
                mutualEstimates: mutualEstimates
            )
            return merge(domainUse, bodyUse)
        case .sigma(let hint, let domain, let body):
            let domainUse = scanning(
                parameter,
                parameters: parameters,
                in: domain,
                positive: positive,
                inductiveName: inductiveName,
                visiting: visiting,
                mutualEstimates: mutualEstimates
            )
            var used = term.freeVariables
            used.insert(parameter)
            let name = freshBinder(hint, used: &used)
            let bodyUse = scanning(
                parameter,
                parameters: parameters,
                in: body.instantiated(with: .variable(name)),
                positive: positive,
                inductiveName: inductiveName,
                visiting: visiting,
                mutualEstimates: mutualEstimates
            )
            return merge(domainUse, bodyUse)
        case .application:
            let (head, arguments) = InductiveFamily.peelApplicationSpine(term)
            let passedThrough = arguments.count >= parameters.count
                && zip(arguments.prefix(parameters.count), parameters).allSatisfy { argument, name in
                    if case .variable(let variable) = argument.kind { return variable == name }
                    return false
                }
            if positive,
               inductiveHead(head, equals: inductiveName),
               passedThrough,
               arguments.dropFirst(parameters.count).allSatisfy({ !$0.freeVariables.contains(parameter) }) {
                return .absent
            }
            if let foreignName = closedForeignInductiveName(head, otherThan: inductiveName) {
                return composeThroughClosedInductive(
                    foreignName,
                    arguments: arguments,
                    parameter: parameter,
                    parameters: parameters,
                    positive: positive,
                    inductiveName: inductiveName,
                    visiting: visiting,
                    mutualEstimates: mutualEstimates
                )
            }
            return term.freeVariables.contains(parameter) ? .refused : .absent
        default:
            return term.freeVariables.contains(parameter) ? .refused : .absent
        }
    }

    /// Head of a closed inductive application that is not `inductiveName`.
    private func closedForeignInductiveName(_ head: Term, otherThan inductiveName: String) -> String? {
        guard let rawName = InductiveFamily.eliminationHeadName(head),
              let declaration = declarations.lookup(rawName)
                ?? declarations.lookup(resolvingQualifiedName: rawName),
              declaration.kind == .inductive,
              declaration.name != inductiveName,
              declarations.isInductiveClosed(declaration.name)
        else { return nil }
        return declaration.name
    }

    /// Walk arguments of closed `J` under `J`'s own parameter variances.
    private func composeThroughClosedInductive(
        _ foreignName: String,
        arguments: [Term],
        parameter: String,
        parameters: [String],
        positive: Bool,
        inductiveName: String,
        visiting: Set<String>,
        mutualEstimates: [String: [SingleParameterVariance]]?
    ) -> ParameterOccurrence {
        let variances: [SingleParameterVariance]
        if let estimate = mutualEstimates?[foreignName] {
            variances = estimate
        } else if let computed = parameterVariances(of: foreignName, visiting: visiting) {
            variances = computed
        } else {
            return arguments.contains(where: { $0.freeVariables.contains(parameter) })
                ? .refused
                : .absent
        }
        guard variances.count <= arguments.count else {
            return arguments.contains(where: { $0.freeVariables.contains(parameter) })
                ? .refused
                : .absent
        }
        var result: ParameterOccurrence = .absent
        for index in arguments.indices {
            let argument = arguments[index]
            if index < variances.count {
                switch variances[index] {
                case .covariant:
                    result = merge(
                        result,
                        scanning(
                            parameter,
                            parameters: parameters,
                            in: argument,
                            positive: positive,
                            inductiveName: inductiveName,
                            visiting: visiting,
                            mutualEstimates: mutualEstimates
                        )
                    )
                case .contravariant:
                    result = merge(
                        result,
                        scanning(
                            parameter,
                            parameters: parameters,
                            in: argument,
                            positive: !positive,
                            inductiveName: inductiveName,
                            visiting: visiting,
                            mutualEstimates: mutualEstimates
                        )
                    )
                case .invariant:
                    if argument.freeVariables.contains(parameter) {
                        return .refused
                    }
                }
            } else if argument.freeVariables.contains(parameter) {
                return .refused
            }
            if case .refused = result { return .refused }
        }
        return result
    }

    private func merge(_ left: ParameterOccurrence, _ right: ParameterOccurrence) -> ParameterOccurrence {
        switch (left, right) {
        case (.refused, _), (_, .refused):
            return .refused
        case (.positive, .negative), (.negative, .positive):
            return .refused
        case (.positive, _), (_, .positive):
            return .positive
        case (.negative, _), (_, .negative):
            return .negative
        default:
            return .absent
        }
    }

    private func inductiveHead(_ head: Term, equals inductiveName: String) -> Bool {
        guard let rawName = InductiveFamily.eliminationHeadName(head) else { return false }
        if rawName == inductiveName { return true }
        if let declaration = declarations.lookup(rawName), declaration.name == inductiveName { return true }
        if let declaration = declarations.lookup(resolvingQualifiedName: rawName),
           declaration.name == inductiveName {
            return true
        }
        return false
    }

    private func freshBinder(_ hint: String, used: inout Set<String>) -> String {
        let name = used.contains(hint) ? Term.freshName(avoiding: used) : hint
        used.insert(name)
        return name
    }

    /// Definitional equality only — no metavariable solving (trusted checking).
    private mutating func ensureConvertible(expected: Term, actual: Term) throws {
        if expected == actual { return }
        let normalizedExpected = try normalizedForComparison(expected)
        let normalizedActual = try normalizedForComparison(actual)
        if normalizedExpected == normalizedActual { return }
        if conversion.areDefinitionallyEqualAssumingNormalized(
            normalizedExpected,
            normalizedActual
        ) {
            return
        }
        if try typedConvertibilityFallback(normalizedExpected, normalizedActual) {
            return
        }
        throw TypeError.typeMismatch(expected: expected, actual: actual)
    }

    /// Conversion first; on failure, solve metavariables via unification (type inference).
    private mutating func ensureConvertibleOrInfer(expected: Term, actual: Term) throws {
        if expected == actual { return }
        let normalizedExpected = try normalizedForComparison(expected)
        let normalizedActual = try normalizedForComparison(actual)
        if normalizedExpected == normalizedActual { return }
        if conversion.areDefinitionallyEqualAssumingNormalized(
            normalizedExpected,
            normalizedActual
        ) {
            return
        }
        if try typedConvertibilityFallback(normalizedExpected, normalizedActual) {
            return
        }
        do {
            try Unifier.unify(
                normalizedExpected,
                normalizedActual,
                conversion: conversion,
                unfolding: conversionUnfolding(),
                context: &metavariables
            )
        } catch is UnificationError {
            throw TypeError.typeMismatch(expected: expected, actual: actual)
        }
    }

    /// When structural equality fails, infer a shared type and apply Π-η / proof irrelevance.
    private mutating func typedConvertibilityFallback(_ left: Term, _ right: Term) throws -> Bool {
        guard typedConvertibilityDepth == 0 else { return false }
        typedConvertibilityDepth += 1
        defer { typedConvertibilityDepth -= 1 }

        let environment = typingEnvironment
        guard let leftType = try? typeCheck(term: left, environment: environment),
              let rightType = try? typeCheck(term: right, environment: environment)
        else {
            return false
        }
        let normalizedLeftType = try normalizedForComparison(leftType)
        let normalizedRightType = try normalizedForComparison(rightType)
        guard conversion.areDefinitionallyEqualAssumingNormalized(
            normalizedLeftType,
            normalizedRightType
        ) else {
            return false
        }
        return try areConvertibleTyped(
            left,
            right,
            at: normalizedLeftType,
            environment: environment
        )
    }

    private mutating func areConvertibleTyped(
        _ left: Term,
        _ right: Term,
        at type: Term,
        environment: [String: Term]
    ) throws -> Bool {
        if left == right { return true }
        let normalizedLeft = try normalizedForComparison(left)
        let normalizedRight = try normalizedForComparison(right)
        if conversion.areDefinitionallyEqualAssumingNormalized(normalizedLeft, normalizedRight) {
            return true
        }

        let normalizedType = try normalizeForChecking(type)
        let sortOfType = try typeCheck(term: normalizedType, environment: environment)
        if case .prop = try normalizeForChecking(sortOfType).kind {
            return true
        }

        if case .pi(let hint, let domain, let rawBody) = normalizedType.kind {
            var used = Set(environment.keys)
            used.formUnion(normalizedLeft.freeVariables)
            used.formUnion(normalizedRight.freeVariables)
            used.formUnion(domain.freeVariables)
            let name = freshBinder(hint, used: &used)
            var extended = environment
            extended[name] = domain
            let argument = Term.variable(name)
            let leftApp = Term.application(function: normalizedLeft, argument: argument)
            let rightApp = Term.application(function: normalizedRight, argument: argument)
            let bodyType = rawBody.instantiated(with: argument)
            return try areConvertibleTyped(
                leftApp,
                rightApp,
                at: bodyType,
                environment: extended
            )
        }

        return false
    }

    private mutating func normalizeForChecking(_ term: Term) throws -> Term {
        let withHoles = expandPolymorphicConstants(in: instantiateHoles(in: term))
        if let cached = normalizationCache[withHoles.internID] {
            return cached
        }
        do {
            let result = try conversion.normalize(
                withHoles,
                budget: &reductionBudget,
                unfolding: conversionUnfolding()
            )
            normalizationCache[withHoles.internID] = result
            return result
        } catch ReductionError.outOfFuel {
            throw TypeError.reductionOutOfBounds(term)
        }
    }

    private mutating func normalizedForComparison(_ term: Term) throws -> Term {
        let withHoles = expandPolymorphicConstants(in: instantiateHoles(in: term))
        if let cached = comparisonNormalizationCache[withHoles.internID] {
            return cached
        }
        do {
            let result = try comparisonConversion.normalize(
                withHoles,
                budget: &reductionBudget,
                unfolding: conversionUnfolding()
            )
            comparisonNormalizationCache[withHoles.internID] = result
            return result
        } catch ReductionError.outOfFuel {
            throw TypeError.reductionOutOfBounds(term)
        }
    }

    private func expectUniverseLevel(of term: Term, inferredType: Term) throws -> UniverseLevel {
        guard case .universe(let level) = inferredType.kind else {
            throw TypeError.expectedUniverse(term, inferredType)
        }
        return level
    }

    /// Record `lower ≤ upper` for later cumulativity checks.
    public mutating func assumeLevel(_ lower: UniverseLevel, lessOrEqual upper: UniverseLevel) {
        universeConstraints.assumeLessOrEqual(lower, upper)
    }

    private func identityLevels(for declaration: Declaration) -> [UniverseLevel] {
        declaration.levelParameters.map { .variable($0) }
    }

    private func typeOfDeclaration(_ declaration: Declaration, levels: [UniverseLevel]) throws -> Term {
        guard levels.count == declaration.levelParameters.count else {
            throw TypeError.universeArgumentMismatch(
                name: declaration.name,
                expected: declaration.levelParameters.count,
                actual: levels.count
            )
        }
        var substituted = declaration.type.substitutingLevels(levelSubstitution(
            parameters: declaration.levelParameters,
            levels: levels
        ))
        if declaration.kind == .constructor,
           let parent = inductiveName(inConstructorType: declaration.type),
           !levels.isEmpty
        {
            substituted = substituted.substituting(
                name: parent,
                with: .constant(parent, levels: levels)
            )
        }
        return instantiateHoles(in: substituted)
    }

    private func levelSubstitution(
        parameters: [String],
        levels: [UniverseLevel]
    ) -> [String: UniverseLevel] {
        Dictionary(uniqueKeysWithValues: zip(parameters, levels))
    }

    /// Replace valued polymorphic constants with their level-substituted bodies.
    private func expandPolymorphicConstants(in term: Term) -> Term {
        switch term.kind {
        case .constant(let name, let levels):
            if let declaration = declarations.lookup(name)
                ?? declarations.lookup(resolvingQualifiedName: name),
               let value = declaration.value,
               declaration.kind == .definition
                || declaration.kind == .theorem
                || declaration.kind == .constant,
               levels.count == declaration.levelParameters.count
            {
                let substituted = value.substitutingLevels(levelSubstitution(
                    parameters: declaration.levelParameters,
                    levels: levels
                ))
                return expandPolymorphicConstants(in: substituted)
            }
            return term
        case .variable, .boundVariable, .hole, .universe, .prop:
            return term
        case .application(let function, let argument):
            return .application(
                function: expandPolymorphicConstants(in: function),
                argument: expandPolymorphicConstants(in: argument)
            )
        case .pi(let hint, let type, let body):
            return .rawPi(
                hint: hint,
                type: expandPolymorphicConstants(in: type),
                body: expandPolymorphicConstants(in: body)
            )
        case .sigma(let hint, let type, let body):
            return .rawSigma(
                hint: hint,
                type: expandPolymorphicConstants(in: type),
                body: expandPolymorphicConstants(in: body)
            )
        case .abstraction(let hint, let type, let body):
            return .rawAbstraction(
                hint: hint,
                type: expandPolymorphicConstants(in: type),
                body: expandPolymorphicConstants(in: body)
            )
        case .pair(let fst, let snd):
            return .pair(
                fst: expandPolymorphicConstants(in: fst),
                snd: expandPolymorphicConstants(in: snd)
            )
        case .projection(let projected, let index):
            return .projection(expandPolymorphicConstants(in: projected), index: index)
        case .localLet(let hint, let type, let value, let body):
            return .rawLocalLet(
                hint: hint,
                type: expandPolymorphicConstants(in: type),
                value: expandPolymorphicConstants(in: value),
                body: expandPolymorphicConstants(in: body)
            )
        case .inductive(let name, let type):
            return .inductive(name: name, type: expandPolymorphicConstants(in: type))
        case .constructor(let name, let inductiveName, let type):
            return .constructor(
                name: name,
                inductiveName: inductiveName,
                type: expandPolymorphicConstants(in: type)
            )
        case .match(let scrutinee, let motive, let cases):
            return .match(
                scrutinee: expandPolymorphicConstants(in: scrutinee),
                motive: expandPolymorphicConstants(in: motive),
                cases: cases.mapValues { expandPolymorphicConstants(in: $0) }
            )
        }
    }

    /// A Π or λ domain is a type when it inhabits `Typeᵢ` or `Prop`.
    private func expectDomainSort(of term: Term, inferredType: Term) throws {
        if case .prop = inferredType.kind { return }
        _ = try expectUniverseLevel(of: term, inferredType: inferredType)
    }

    private mutating func eliminationTarget(of type: Term) throws -> (name: String, indices: [Term])? {
        let normalized = try normalizedForComparison(type)
        guard let target = InductiveFamily.eliminationTarget(from: normalized) else {
            return nil
        }
        guard isRegisteredEliminationFamily(target.name) else {
            return nil
        }
        return target
    }

    private func isRegisteredEliminationFamily(_ name: String) -> Bool {
        guard let declaration = declarations.lookup(name) else {
            return false
        }
        switch declaration.kind {
        case .inductive:
            return true
        case .definition, .constant, .theorem:
            return InductiveFamily.isIndexedFamilyType(declaration.type)
        case .axiom, .constructor:
            return false
        }
    }

    private func constructorReturnsInductive(_ type: Term, inductiveName: String) -> Bool {
        guard let head = InductiveFamily.codomainHead(type) else {
            return false
        }
        return head.name == inductiveName
    }

    /// Verifies strict positivity for constructor types registered against an inductive.
    public func checkConstructorPositivity(
        inductiveName: String,
        constructorType: Term
    ) throws {
        do {
            try PositivityChecker(unfolding: typeUnfolding()).check(
                inductiveName: inductiveName,
                constructorTypes: [constructorType]
            )
        } catch let PositivityError.negativeOccurrence(inductive, occurrence) {
            throw TypeError.nonStrictlyPositive(inductive: inductive, occurrence: occurrence)
        } catch let PositivityError.unresolvedHole(hole, inductive, occurrence) {
            throw TypeError.unresolvedPositivityHole(hole, inductive: inductive, occurrence: occurrence)
        }
    }

    /// Verifies predicative universe policy for a constructor of an inductive in ``Term/universe`` *i*.
    public func checkConstructorUniverses(
        inductiveName: String,
        constructorType: Term
    ) throws {
        if case .prop = try inductiveSort(for: inductiveName) {
            return
        }
        let level = try inductiveLevel(for: inductiveName)
        let skip = declarations.lookup(inductiveName).map { InductiveFamily.telescopeLength($0.type) } ?? 0
        do {
            try UniverseChecker().checkConstructorType(
                constructorType,
                inductiveName: inductiveName,
                inductiveLevel: level,
                skipLeadingDomains: skip
            )
        } catch let UniversePolicyError.impredicativeQuantification(inductive, universeLevel, occurrence) {
            throw TypeError.impredicativeQuantification(
                inductive: inductive,
                universeLevel: universeLevel,
                occurrence: occurrence
            )
        }
    }

    private func checkConstructorRegistration(
        inductiveName: String,
        constructorType: Term
    ) throws {
        try checkConstructorPositivity(inductiveName: inductiveName, constructorType: constructorType)
        try checkConstructorUniverses(inductiveName: inductiveName, constructorType: constructorType)
    }

    /// `Prop` inductives eliminate into `Type` only when they are empty, or have one
    /// constructor whose arguments all inhabit `Prop`.
    private mutating func permitsLargeEliminationFromProp(
        _ inductiveName: String,
        environment: [String: Term]
    ) throws -> Bool {
        let constructors = declarations.constructors(for: inductiveName)
        if constructors.isEmpty { return true }
        guard constructors.count == 1, let constructor = constructors.first else { return false }
        for (_, domain) in peelPiParams(from: constructor.type) {
            let domainSort = try typeCheck(term: domain, environment: environment)
            if case .prop = domainSort.kind { continue }
            return false
        }
        return true
    }

    private func inductiveSort(for inductiveName: String) throws -> InductiveFamily.FamilySort {
        guard let declaration = declarations.lookup(inductiveName) else {
            throw TypeError.unknownInductive(inductiveName)
        }
        switch declaration.kind {
        case .inductive, .definition, .constant, .theorem:
            guard let sort = InductiveFamily.familySort(declaration.type) else {
                throw TypeError.invalidInductiveSort(inductiveName, declaration.type)
            }
            return sort
        case .axiom, .constructor:
            throw TypeError.unknownInductive(inductiveName)
        }
    }

    private func inductiveLevel(for inductiveName: String) throws -> UniverseLevel {
        guard case .type(let level) = try inductiveSort(for: inductiveName) else {
            let sort = declarations.lookup(inductiveName)?.type ?? .prop
            throw TypeError.invalidInductiveSort(inductiveName, sort)
        }
        return level
    }

    /// Verifies strict positivity and predicative universes for every constructor.
    public func checkInductivePositivity(inductiveName: String) throws {
        let constructorTypes = declarations.constructors(for: inductiveName).map(\.type)
        do {
            try PositivityChecker(unfolding: typeUnfolding()).check(
                inductiveName: inductiveName,
                constructorTypes: constructorTypes
            )
        } catch let PositivityError.negativeOccurrence(inductive, occurrence) {
            throw TypeError.nonStrictlyPositive(inductive: inductive, occurrence: occurrence)
        } catch let PositivityError.unresolvedHole(hole, inductive, occurrence) {
            throw TypeError.unresolvedPositivityHole(hole, inductive: inductive, occurrence: occurrence)
        }
        if case .type(let level) = try inductiveSort(for: inductiveName) {
            let skip = declarations.lookup(inductiveName).map { InductiveFamily.telescopeLength($0.type) } ?? 0
            for constructorType in constructorTypes {
                do {
                    try UniverseChecker().checkConstructorType(
                        constructorType,
                        inductiveName: inductiveName,
                        inductiveLevel: level,
                        skipLeadingDomains: skip
                    )
                } catch let UniversePolicyError.impredicativeQuantification(inductive, universeLevel, occurrence) {
                    throw TypeError.impredicativeQuantification(
                        inductive: inductive,
                        universeLevel: universeLevel,
                        occurrence: occurrence
                    )
                }
            }
        }
    }

    /// Closes an inductive block after all constructors are registered.
    ///
    /// Re-validates strict positivity for every constructor, marks the inductive closed,
    /// and enables ``Term/match`` elimination on that type.
    public mutating func closeInductive(_ inductiveName: String) throws {
        try closeInductive(mutualBlock: [inductiveName])
    }

    /// Closes a mutual inductive block after all constructors are registered.
    public mutating func closeInductive(mutualBlock: Set<String>) throws {
        do {
            try declarations.closeInductive(mutualBlock: mutualBlock)
        } catch let DeclarationEnvironmentError.unknownInductive(name) {
            throw TypeError.unknownInductive(name)
        } catch let DeclarationEnvironmentError.inductiveAlreadyClosed(name) {
            throw TypeError.inductiveAlreadyClosed(name)
        } catch let DeclarationEnvironmentError.incompleteMutualBlock(missing, referencedBy) {
            throw TypeError.incompleteMutualBlock(missing: missing, referencedBy: referencedBy)
        } catch let DeclarationEnvironmentError.inconsistentDeclaration(name, type) {
            throw TypeError.inconsistentDeclaration(name, type)
        } catch let DeclarationEnvironmentError.invalidInductiveSort(name, sort) {
            throw TypeError.invalidInductiveSort(name, sort)
        } catch let PositivityError.negativeOccurrence(inductive, occurrence) {
            throw TypeError.nonStrictlyPositive(inductive: inductive, occurrence: occurrence)
        } catch let PositivityError.unresolvedHole(hole, inductive, occurrence) {
            throw TypeError.unresolvedPositivityHole(hole, inductive: inductive, occurrence: occurrence)
        } catch let UniversePolicyError.impredicativeQuantification(inductive, universeLevel, occurrence) {
            throw TypeError.impredicativeQuantification(
                inductive: inductive,
                universeLevel: universeLevel,
                occurrence: occurrence
            )
        }
    }

    // MARK: - Declarations and δ-reduction

    private mutating func registerDeclaration(_ declaration: Declaration) throws {
        do {
            try declarations.commitValidatedDeclaration(declaration)
        } catch let DeclarationEnvironmentError.inductiveAlreadyClosed(name) {
            throw TypeError.inductiveAlreadyClosed(name)
        } catch let DeclarationEnvironmentError.missingInductiveDeclaration(name) {
            throw TypeError.unknownInductive(name)
        } catch let DeclarationEnvironmentError.invalidInductiveSort(name, sort) {
            throw TypeError.invalidInductiveSort(name, sort)
        } catch let PositivityError.negativeOccurrence(inductive, occurrence) {
            throw TypeError.nonStrictlyPositive(inductive: inductive, occurrence: occurrence)
        } catch let PositivityError.unresolvedHole(hole, inductive, occurrence) {
            throw TypeError.unresolvedPositivityHole(hole, inductive: inductive, occurrence: occurrence)
        } catch let UniversePolicyError.impredicativeQuantification(inductive, universeLevel, occurrence) {
            throw TypeError.impredicativeQuantification(
                inductive: inductive,
                universeLevel: universeLevel,
                occurrence: occurrence
            )
        }
    }

    private func recursiveCheckEnvironment(for declaration: Declaration) -> [String: Term] {
        switch declaration.kind {
        case .definition, .theorem, .constant:
            return [declaration.name: declaration.type]
        default:
            return [:]
        }
    }

    private func requiresFullyResolvedTerms(_ kind: DeclarationKind) -> Bool {
        switch kind {
        case .definition, .theorem, .constant, .axiom:
            return true
        case .constructor, .inductive:
            return false
        }
    }

    private func rejectUnresolvedTermHoles(in term: Term) throws {
        let resolved = instantiateHoles(in: term)
        if let hole = unresolvedTermHoles(in: resolved).sorted().first {
            throw TypeError.unresolvedHole(hole, in: term)
        }
    }

    private func unresolvedTermHoles(in term: Term) -> Set<String> {
        switch term.kind {
        case .hole(let name):
            return [name]
        case .variable, .constant, .boundVariable, .universe, .prop:
            return []
        case .application(let function, let argument):
            return unresolvedTermHoles(in: function).union(unresolvedTermHoles(in: argument))
        case .abstraction(_, _, let body):
            return unresolvedTermHoles(in: body)
        case .localLet(_, let type, let value, let body):
            return unresolvedTermHoles(in: type)
                .union(unresolvedTermHoles(in: value))
                .union(unresolvedTermHoles(in: body))
        case .pi(_, let domain, let body), .sigma(_, let domain, let body):
            return unresolvedTermHoles(in: domain).union(unresolvedTermHoles(in: body))
        case .pair(let fst, let snd):
            return unresolvedTermHoles(in: fst).union(unresolvedTermHoles(in: snd))
        case .projection(let projected, _):
            return unresolvedTermHoles(in: projected)
        case .match(let scrutinee, let motive, let cases):
            return cases.values.reduce(
                unresolvedTermHoles(in: scrutinee).union(unresolvedTermHoles(in: motive))
            ) { partial, branch in
                partial.union(unresolvedTermHoles(in: branch))
            }
        case .inductive(_, let type), .constructor(_, _, let type):
            return unresolvedTermHoles(in: type)
        }
    }

    private func transparentDefinitions() -> [String: Term] {
        var unfolding: [String: Term] = [:]
        for declaration in declarations.allDeclarations {
            guard let value = declaration.value else { continue }
            switch declaration.kind {
            case .definition, .theorem, .constant:
                if InductiveFamily.isIndexedFamilyType(declaration.type) {
                    continue
                }
                unfolding[declaration.name] = value
                unfolding[declaration.qualifiedName] = value
            case .axiom, .inductive, .constructor:
                break
            }
        }
        return unfolding
    }

    private func typeUnfolding() -> [String: Term] {
        transparentDefinitions()
    }

    /// δ-definitions and registered constructor heads for normalization during checking.
    func conversionUnfolding() -> [String: Term] {
        reductionUnfolding()
    }

    /// δ-definitions plus registered constructor heads for match reduction and conversion.
    private func reductionUnfolding() -> [String: Term] {
        var unfolding = typeUnfolding()
        for declaration in declarations.allDeclarations where declaration.kind == .constructor {
            guard let inductiveName = inductiveName(inConstructorType: declaration.type) else { continue }
            let head = Term.constructor(
                name: declaration.name,
                inductiveName: inductiveName,
                type: declaration.type
            )
            unfolding[declaration.name] = head
            unfolding[declaration.qualifiedName] = head
        }
        return unfolding
    }

    private func inductiveName(inConstructorType type: Term) -> String? {
        InductiveFamily.codomainHead(type)?.name
    }

    // MARK: - Match elimination

    private func allConstructors(for inductiveName: String) -> [String] {
        declarations.allDeclarations
            .filter {
                $0.kind == .constructor
                    && constructorReturnsInductive($0.type, inductiveName: inductiveName)
            }
            .map(\.name)
            .sorted()
    }

    private func lookupMatchConstructor(_ name: String, inductiveName: String) -> Declaration? {
        if let declaration = declarations.lookup(name),
           declaration.kind == .constructor,
           constructorReturnsInductive(declaration.type, inductiveName: inductiveName) {
            return declaration
        }
        if let declaration = declarations.lookup(resolvingQualifiedName: name),
           declaration.kind == .constructor,
           constructorReturnsInductive(declaration.type, inductiveName: inductiveName) {
            return declaration
        }
        return declarations.allDeclarations.first {
            $0.kind == .constructor
                && $0.name == name
                && constructorReturnsInductive($0.type, inductiveName: inductiveName)
        }
    }

    private func resolvePatternType(_ type: Term, name: String, environment: [String: Term]) -> Term {
        if case .hole = type.kind, let resolved = environment[name] {
            return resolved
        }
        return type
    }

    private mutating func peelExpectedAbstractionBody(
        _ expected: Term,
        param: String,
        paramType: Term
    ) throws -> Term? {
        let normalized = try normalizeForChecking(expected)
        guard case .pi(_, let domain, let rawBody) = normalized.kind else { return nil }
        do {
            try ensureConvertibleOrInfer(expected: domain, actual: paramType)
        } catch {
            return nil
        }
        // Open with the abstraction-under-check's binder name (already freshened when it
        // collided). The body was opened with that same name, so both sides share it.
        return rawBody.instantiated(with: .variable(param))
    }

    /// Peels a Π-chain, opening each binder with its own stored hint as we go so that a
    /// later (dependent) domain's reference to an earlier parameter comes back as
    /// `.variable(thatParameter)` rather than a raw bound index.
    private func peelPiParams(from type: Term) -> [(String, Term)] {
        var params: [(String, Term)] = []
        var current = type
        while case .pi(let param, let domain, let rawBody) = current.kind {
            params.append((param, domain))
            current = rawBody.instantiated(with: .variable(param))
        }
        return params
    }

    private func lambdaArity(of term: Term) -> Int {
        var count = 0
        var current = term
        while case .abstraction(let hint, _, let rawBody) = current.kind {
            count += 1
            current = rawBody.instantiated(with: .variable(hint))
        }
        return count
    }

    /// Builds *c x₁ … xₙ* for motive application at a match branch.
    private func constructorInstance(
        constructorName: String,
        inductiveName: String,
        parameters: [(String, Term)]
    ) -> Term {
        if parameters.isEmpty {
            return .variable(constructorName)
        }
        var term = Term.variable(constructorName)
        for (paramName, _) in parameters {
            term = .application(function: term, argument: .variable(paramName))
        }
        return term
    }

    /// Applies motive *C* to constructor instance *c x₁ … xₙ*: *C (c x₁ … xₙ)*.
    ///
    /// The motive binder is a de Bruijn index, so instantiate the raw body directly with
    /// `instance`; no binder-name collision handling is required.
    private func applyMotive(_ motive: Term, to instance: Term) -> Term {
        if case .abstraction(_, _, let rawBody) = motive.kind {
            return rawBody.instantiated(with: instance)
        }
        return Term.application(function: motive, argument: instance)
    }

    private mutating func expectedMatchBranchType(
        constructorName: String,
        inductiveName: String,
        constructorType: Term,
        branch: Term,
        scrutinee: Term,
        scrutineeIndices: [Term],
        motive: Term,
        environment: [String: Term]
    ) throws -> (Term, [String: Term]) {
        let parameters = peelPiParams(from: constructorType)
        let branchLambdaParams = peelLambdaParams(
            from: branch,
            expectedArity: parameters.count,
            avoiding: environment
        )
        let binderSubstitutions = constructorToBranchBinderSubstitutions(
            constructorParameters: parameters,
            branchLambdaParameters: branchLambdaParams
        )
        let argumentInstantiation = try constructorArgumentInstantiation(
            constructorName: constructorName,
            constructorType: constructorType,
            constructorParameters: parameters,
            binderSubstitutions: binderSubstitutions,
            scrutinee: scrutinee
        )
        var branchEnvironment = environment
        for (param, domain) in argumentInstantiation.parameters {
            branchEnvironment[param] = domain
        }
        for (name, domain) in branchLambdaParams {
            branchEnvironment[name] = domain
        }
        try ensureConstructorIndicesMatchScrutinee(
            constructorName: constructorName,
            expectedIndices: argumentInstantiation.indices,
            scrutineeIndices: scrutineeIndices,
            environment: branchEnvironment,
            flexibleBinders: Set(branchLambdaParams.map(\.0))
        )
        let instance = constructorInstance(
            constructorName: constructorName,
            inductiveName: inductiveName,
            parameters: argumentInstantiation.parameters
        )
        let motiveInstance = applyMotive(motive, to: instance)
        let normalizedMotiveInstance = try normalizeForChecking(motiveInstance)
        let branchBodyType = try motiveBranchTargetType(
            normalizedMotiveInstance,
            environment: branchEnvironment
        )
        var branchType = branchBodyType
        for (param, domain) in argumentInstantiation.parameters.reversed() {
            branchType = .pi(param: param, type: domain, body: branchType)
        }
        return (branchType, branchEnvironment)
    }

    private struct ConstructorArgumentInstantiation {
        let parameters: [(String, Term)]
        let indices: [Term]
    }

    /// Instantiates constructor parameter domains and return indices using scrutinee arguments when available.
    private mutating func constructorArgumentInstantiation(
        constructorName: String,
        constructorType: Term,
        constructorParameters: [(String, Term)],
        binderSubstitutions: [(String, Term)],
        scrutinee: Term
    ) throws -> ConstructorArgumentInstantiation {
        guard let constructorHead = InductiveFamily.codomainHead(constructorType) else {
            return ConstructorArgumentInstantiation(
                parameters: constructorParameters,
                indices: []
            )
        }
        var indices = constructorHead.indices
        var instantiatedParameters: [(String, Term)] = []

        if let arguments = try scrutineeConstructorArguments(
            scrutinee: scrutinee,
            constructorName: constructorName,
            parameterCount: constructorParameters.count
        ) {
            // Concrete arguments instantiate indices by constructor parameter name.
            // Renaming to branch binders first would erase those names.
            var priorSubstitutions: [(String, Term)] = []
            for ((param, domain), argument) in zip(constructorParameters, arguments) {
                let instantiatedDomain = instantiateConstructorParameterDomain(
                    domain,
                    priorBindings: priorSubstitutions
                )
                instantiatedParameters.append((param, instantiatedDomain))
                priorSubstitutions.append((param, argument))
                indices = indices.map { $0.substituting(name: param, with: argument) }
            }
        } else {
            instantiatedParameters = constructorParameters
            for (name, replacement) in binderSubstitutions {
                indices = indices.map { $0.substituting(name: name, with: replacement) }
            }
        }

        return ConstructorArgumentInstantiation(
            parameters: instantiatedParameters,
            indices: indices
        )
    }

    private func instantiateConstructorParameterDomain(
        _ domain: Term,
        priorBindings: [(String, Term)]
    ) -> Term {
        var instantiated = domain
        for (param, argument) in priorBindings {
            instantiated = instantiated.substituting(name: param, with: argument)
        }
        return instantiated
    }

    /// Enforces CIC *indices_matter*: constructor return indices must unify with scrutinee indices.
    private mutating func ensureConstructorIndicesMatchScrutinee(
        constructorName: String,
        expectedIndices: [Term],
        scrutineeIndices: [Term],
        environment: [String: Term],
        flexibleBinders: Set<String>
    ) throws {
        guard expectedIndices.count == scrutineeIndices.count else {
            let expected = expectedIndices.first ?? .universe(0)
            let actual = scrutineeIndices.first ?? .universe(0)
            throw TypeError.indexMismatch(
                constructor: constructorName,
                expected: expected,
                actual: actual
            )
        }
        for (expectedIndex, actualIndex) in zip(expectedIndices, scrutineeIndices) {
            do {
                try ensureConvertibleInEnvironment(
                    expected: expectedIndex,
                    actual: actualIndex,
                    environment: environment
                )
            } catch let TypeError.typeMismatch {
                guard indicesRefine(
                    expected: expectedIndex,
                    actual: actualIndex,
                    flexibles: flexibleBinders
                ) else {
                    throw TypeError.indexMismatch(
                        constructor: constructorName,
                        expected: expectedIndex,
                        actual: actualIndex
                    )
                }
            }
        }
    }

    /// Branch binders in a return index are refinable. `succ #0` matches `succ k`
    /// by solving `#0 := k`; a rigid mismatch such as `zero` against `succ k` does not.
    private mutating func indicesRefine(expected: Term, actual: Term, flexibles: Set<String>) -> Bool {
        var flexibleExpected = expected
        var introduced: Set<String> = []
        for name in flexibles where flexibleExpected.freeVariables.contains(name) {
            let hole = "index-\(name)"
            introduced.insert(hole)
            flexibleExpected = flexibleExpected.substituting(name: name, with: .hole(hole))
        }
        guard !introduced.isEmpty else { return false }
        var context: [String: Term] = [:]
        do {
            try Unifier.unify(
                flexibleExpected,
                actual,
                unfolding: conversionUnfolding(),
                context: &context
            )
        } catch {
            return false
        }
        return context.keys.allSatisfy { introduced.contains($0) }
    }

    /// Peels a λ-telescope, freshening binder hints that collide with `environment` or
    /// earlier opened parameters so locally nameless opening cannot capture outer names.
    private func peelLambdaParams(
        from term: Term,
        expectedArity: Int,
        avoiding environment: [String: Term]
    ) -> [(String, Term)] {
        var params: [(String, Term)] = []
        var current = term
        var usedNames = Set(environment.keys)
        while params.count < expectedArity, case .abstraction(let hint, let type, let rawBody) = current.kind {
            let name = freshenBinderHint(hint, used: &usedNames)
            params.append((name, type))
            current = rawBody.instantiated(with: .variable(name))
        }
        return params
    }

    /// Returns `hint` when unused; otherwise a `#n` name from ``Term.freshName(avoiding:)``.
    private func freshenBinderHint(_ hint: String, used: inout Set<String>) -> String {
        let name = used.contains(hint) ? Term.freshName(avoiding: used) : hint
        used.insert(name)
        return name
    }

    private func constructorToBranchBinderSubstitutions(
        constructorParameters: [(String, Term)],
        branchLambdaParameters: [(String, Term)]
    ) -> [(String, Term)] {
        zip(constructorParameters, branchLambdaParameters).map { constructorParam, branchParam in
            (constructorParam.0, .variable(branchParam.0))
        }
    }

    private mutating func ensureConvertibleInEnvironment(
        expected: Term,
        actual: Term,
        environment: [String: Term]
    ) throws {
        try ensureTermIsScoped(expected, environment: environment)
        try ensureTermIsScoped(actual, environment: environment)
        let previousEnvironment = typingEnvironment
        typingEnvironment = environment
        defer { typingEnvironment = previousEnvironment }
        try ensureConvertible(expected: expected, actual: actual)
    }

    private func ensureTermIsScoped(_ term: Term, environment: [String: Term]) throws {
        for name in term.freeVariables.sorted() {
            if environment[name] != nil { continue }
            if declarations.lookup(name) != nil { continue }
            if declarations.lookup(resolvingQualifiedName: name) != nil { continue }
            throw TypeError.unboundVariable(name)
        }
    }

    /// When the scrutinee is headed by ``constructorName``, returns its applied arguments.
    private mutating func scrutineeConstructorArguments(
        scrutinee: Term,
        constructorName: String,
        parameterCount: Int
    ) throws -> [Term]? {
        let normalized = try normalizeForChecking(scrutinee)
        let (head, arguments) = InductiveFamily.peelApplicationSpine(normalized)
        let resolvedHead = resolveMatchConstructorHead(head)
        guard case .constructor(let name, _, _) = resolvedHead.kind, name == constructorName else {
            return nil
        }
        guard arguments.count == parameterCount else {
            return nil
        }
        return arguments
    }

    private func resolveMatchConstructorHead(_ head: Term) -> Term {
        if case .variable(let name) = head.kind, let unfolded = conversionUnfolding()[name] {
            return resolveMatchConstructorHead(unfolded)
        }
        return head
    }

    /// Type expected for a match branch after applying the motive to a constructor instance.
    private mutating func motiveBranchTargetType(
        _ motiveInstance: Term,
        environment: [String: Term]
    ) throws -> Term {
        switch motiveInstance.kind {
        case .universe, .pi, .application:
            return motiveInstance
        case .variable(let name):
            if environment[name] != nil {
                let variableType = try typeCheck(term: motiveInstance, environment: environment)
                if case .prop = variableType.kind {
                    return motiveInstance
                }
                return variableType
            }
            if declarations.lookup(name) != nil {
                return motiveInstance
            }
            return try typeCheck(term: motiveInstance, environment: environment)
        default:
            return motiveInstance
        }
    }
}
