/// Contiguous backing store for hash-consed ``Term`` nodes.
///
/// Each canonical term is a dense ``TermData`` record in ``storage``; ``Term`` itself is
/// only a lightweight `Int32` handle (`internID`). Child edges are stored as indices into
/// the same array, giving cache-friendly layout and avoiding per-node ARC traffic on the
/// hot allocation path (`swift_allocObject` + retain/release on every factory call).
///
/// Hash-consing (``TermPool``) still deduplicates structurally-identical terms; on a miss
/// we append one ``TermData`` slab instead of allocating a `final class`.
final class TermArena: @unchecked Sendable {
    static let shared = TermArena()

    private let lock = Lock()
    private var storage: ContiguousArray<TermData> = []
    private var table: [InternKey: Int32] = [:]

    private init() {
        storage.reserveCapacity(1_048_576)
        table.reserveCapacity(262_144)
    }

    // MARK: - Intern

    func intern(_ kind: Term.Kind) -> Term {
        intern(TermKindStorage(kind: kind))
    }

    func intern(_ stored: TermKindStorage) -> Term {
        let key = InternKey(storage: stored)
        lock.lock()
        if let existing = table[key] {
            lock.unlock()
            return Term(internID: existing)
        }
        let id = Int32(storage.count)
        let data = TermData(
            storage: stored,
            freeVariables: computeFreeVariables(stored),
            freeMetavariables: computeFreeMetavariables(stored),
            containsMatch: computeContainsMatch(stored),
            hasBoundVariables: computeHasBoundVariables(stored),
            maxBoundIndex: computeMaxBoundIndex(stored)
        )
        storage.append(data)
        table[key] = id
        lock.unlock()
        return Term(internID: id)
    }

    // MARK: - Accessors (called from ``Term`` property getters)

    @inline(__always)
    func storage(for id: Int32) -> TermKindStorage {
        storage[Int(id)].storage
    }

    @inline(__always)
    func kind(for id: Int32) -> Term.Kind {
        storage[Int(id)].storage.kind
    }

    @inline(__always)
    func freeVariables(for id: Int32) -> Set<String> {
        storage[Int(id)].freeVariables
    }

    @inline(__always)
    func freeMetavariables(for id: Int32) -> Set<String> {
        storage[Int(id)].freeMetavariables
    }

    @inline(__always)
    func containsMatch(for id: Int32) -> Bool {
        storage[Int(id)].containsMatch
    }

    @inline(__always)
    func hasBoundVariables(for id: Int32) -> Bool {
        storage[Int(id)].hasBoundVariables
    }

    @inline(__always)
    func maxBoundIndex(for id: Int32) -> Int {
        storage[Int(id)].maxBoundIndex
    }

    func _resetForTesting() {
        lock.withLock {
            storage.removeAll(keepingCapacity: true)
            table.removeAll(keepingCapacity: true)
        }
        GlobalTypeCache.shared._resetForTesting()
    }

    // MARK: - Bottom-up metadata (index-based, no `Kind` reconstruction)

    private func computeFreeVariables(_ kind: TermKindStorage) -> Set<String> {
        switch kind {
        case .variable(let name), .constant(let name, _):
            return [name]
        case .constant, .boundVariable, .hole, .universe, .prop:
            return []
        case .pi(_, let type, let body), .sigma(_, let type, let body), .abstraction(_, let type, let body):
            return storage[Int(type)].freeVariables.union(storage[Int(body)].freeVariables)
        case .application(let function, let argument):
            return storage[Int(function)].freeVariables.union(storage[Int(argument)].freeVariables)
        case .pair(let fst, let snd):
            return storage[Int(fst)].freeVariables.union(storage[Int(snd)].freeVariables)
        case .projection(let term, _):
            return storage[Int(term)].freeVariables
        case .inductive(_, let type):
            return storage[Int(type)].freeVariables
        case .constructor(_, _, let type):
            return storage[Int(type)].freeVariables
        case .match(let scrutinee, let motive, let cases):
            var result = storage[Int(scrutinee)].freeVariables.union(storage[Int(motive)].freeVariables)
            for branch in cases.values {
                result.formUnion(storage[Int(branch)].freeVariables)
            }
            return result
        case .localLet(_, let type, let value, let body):
            return storage[Int(type)].freeVariables
                .union(storage[Int(value)].freeVariables)
                .union(storage[Int(body)].freeVariables)
        }
    }

    private func computeFreeMetavariables(_ kind: TermKindStorage) -> Set<String> {
        switch kind {
        case .hole(let name):
            return [name]
        case .variable, .constant, .boundVariable, .universe, .prop:
            return []
        case .pi(_, let type, let body), .sigma(_, let type, let body), .abstraction(_, let type, let body):
            return storage[Int(type)].freeMetavariables.union(storage[Int(body)].freeMetavariables)
        case .application(let function, let argument):
            return storage[Int(function)].freeMetavariables.union(storage[Int(argument)].freeMetavariables)
        case .pair(let fst, let snd):
            return storage[Int(fst)].freeMetavariables.union(storage[Int(snd)].freeMetavariables)
        case .projection(let term, _):
            return storage[Int(term)].freeMetavariables
        case .inductive(_, let type):
            return storage[Int(type)].freeMetavariables
        case .constructor(_, _, let type):
            return storage[Int(type)].freeMetavariables
        case .match(let scrutinee, let motive, let cases):
            var result = storage[Int(scrutinee)].freeMetavariables.union(storage[Int(motive)].freeMetavariables)
            for branch in cases.values {
                result.formUnion(storage[Int(branch)].freeMetavariables)
            }
            return result
        case .localLet(_, let type, let value, let body):
            return storage[Int(type)].freeMetavariables
                .union(storage[Int(value)].freeMetavariables)
                .union(storage[Int(body)].freeMetavariables)
        }
    }

    private func computeContainsMatch(_ kind: TermKindStorage) -> Bool {
        switch kind {
        case .variable, .constant, .boundVariable, .hole, .universe, .prop:
            return false
        case .pi(_, let type, let body), .sigma(_, let type, let body), .abstraction(_, let type, let body):
            return storage[Int(type)].containsMatch || storage[Int(body)].containsMatch
        case .application(let function, let argument):
            return storage[Int(function)].containsMatch || storage[Int(argument)].containsMatch
        case .pair(let fst, let snd):
            return storage[Int(fst)].containsMatch || storage[Int(snd)].containsMatch
        case .projection(let term, _):
            return storage[Int(term)].containsMatch
        case .inductive(_, let type):
            return storage[Int(type)].containsMatch
        case .constructor(_, _, let type):
            return storage[Int(type)].containsMatch
        case .match:
            return true
        case .localLet(_, let type, let value, let body):
            return storage[Int(type)].containsMatch
                || storage[Int(value)].containsMatch
                || storage[Int(body)].containsMatch
        }
    }

    private func computeHasBoundVariables(_ kind: TermKindStorage) -> Bool {
        switch kind {
        case .boundVariable:
            return true
        case .variable, .constant, .hole, .universe, .prop:
            return false
        case .pi(_, let type, let body), .sigma(_, let type, let body), .abstraction(_, let type, let body):
            return storage[Int(type)].hasBoundVariables || storage[Int(body)].hasBoundVariables
        case .application(let function, let argument):
            return storage[Int(function)].hasBoundVariables || storage[Int(argument)].hasBoundVariables
        case .pair(let fst, let snd):
            return storage[Int(fst)].hasBoundVariables || storage[Int(snd)].hasBoundVariables
        case .projection(let term, _):
            return storage[Int(term)].hasBoundVariables
        case .inductive(_, let type):
            return storage[Int(type)].hasBoundVariables
        case .constructor(_, _, let type):
            return storage[Int(type)].hasBoundVariables
        case .match(let scrutinee, let motive, let cases):
            if storage[Int(scrutinee)].hasBoundVariables { return true }
            if storage[Int(motive)].hasBoundVariables { return true }
            return cases.values.contains { storage[Int($0)].hasBoundVariables }
        case .localLet(_, let type, let value, let body):
            return storage[Int(type)].hasBoundVariables
                || storage[Int(value)].hasBoundVariables
                || storage[Int(body)].hasBoundVariables
        }
    }

    private func computeMaxBoundIndex(_ kind: TermKindStorage) -> Int {
        switch kind {
        case .boundVariable(let index):
            return index
        case .variable, .constant, .hole, .universe, .prop:
            return -1
        case .pi(_, let type, let body), .sigma(_, let type, let body), .abstraction(_, let type, let body):
            let inType = storage[Int(type)].maxBoundIndex
            let inBody = storage[Int(body)].maxBoundIndex
            let shiftedBody = inBody >= 0 ? inBody + 1 : -1
            return max(inType, shiftedBody)
        case .application(let function, let argument):
            return max(storage[Int(function)].maxBoundIndex, storage[Int(argument)].maxBoundIndex)
        case .pair(let fst, let snd):
            return max(storage[Int(fst)].maxBoundIndex, storage[Int(snd)].maxBoundIndex)
        case .projection(let term, _):
            return storage[Int(term)].maxBoundIndex
        case .inductive(_, let type):
            return storage[Int(type)].maxBoundIndex
        case .constructor(_, _, let type):
            return storage[Int(type)].maxBoundIndex
        case .match(let scrutinee, let motive, let cases):
            var maxIndex = max(
                storage[Int(scrutinee)].maxBoundIndex,
                storage[Int(motive)].maxBoundIndex
            )
            for branch in cases.values {
                maxIndex = max(maxIndex, storage[Int(branch)].maxBoundIndex)
            }
            return maxIndex
        case .localLet(_, let type, let value, let body):
            let inType = storage[Int(type)].maxBoundIndex
            let inValue = storage[Int(value)].maxBoundIndex
            let inBody = storage[Int(body)].maxBoundIndex
            let shiftedBody = inBody >= 0 ? inBody + 1 : -1
            return max(inType, inValue, shiftedBody)
        }
    }
}

// MARK: - Flat node payload

struct TermData {
    var storage: TermKindStorage
    var freeVariables: Set<String>
    var freeMetavariables: Set<String>
    var containsMatch: Bool
    var hasBoundVariables: Bool
    /// Largest de Bruijn index occurring in this subtree, or `-1` when none.
    var maxBoundIndex: Int
}

/// Internal tagged union: child edges are `Int32` indices into ``TermArena/storage``.
enum TermKindStorage {
    case variable(String)
    case boundVariable(Int)
    case hole(String)
    case constant(name: String, levels: [UniverseLevel])
    case universe(UniverseLevel)
    case prop
    case pi(hint: String, type: Int32, body: Int32)
    case sigma(hint: String, type: Int32, body: Int32)
    case abstraction(hint: String, type: Int32, body: Int32)
    case pair(fst: Int32, snd: Int32)
    case projection(term: Int32, index: Int)
    case application(function: Int32, argument: Int32)
    case inductive(name: String, type: Int32)
    case constructor(name: String, inductiveName: String, type: Int32)
    case match(scrutinee: Int32, motive: Int32, cases: [String: Int32])
    case localLet(hint: String, type: Int32, value: Int32, body: Int32)

    init(kind: Term.Kind) {
        switch kind {
        case .variable(let name):
            self = .variable(name)
        case .boundVariable(let index):
            self = .boundVariable(index)
        case .hole(let name):
            self = .hole(name)
        case .constant(let name, let levels):
            self = .constant(name: name, levels: levels)
        case .universe(let level):
            self = .universe(level)
        case .prop:
            self = .prop
        case .pi(let hint, let type, let body):
            self = .pi(hint: hint, type: type.internID, body: body.internID)
        case .sigma(let hint, let type, let body):
            self = .sigma(hint: hint, type: type.internID, body: body.internID)
        case .abstraction(let hint, let type, let body):
            self = .abstraction(hint: hint, type: type.internID, body: body.internID)
        case .pair(let fst, let snd):
            self = .pair(fst: fst.internID, snd: snd.internID)
        case .projection(let term, let index):
            self = .projection(term: term.internID, index: index)
        case .application(let function, let argument):
            self = .application(function: function.internID, argument: argument.internID)
        case .inductive(let name, let type):
            self = .inductive(name: name, type: type.internID)
        case .constructor(let name, let inductiveName, let type):
            self = .constructor(name: name, inductiveName: inductiveName, type: type.internID)
        case .match(let scrutinee, let motive, let cases):
            self = .match(
                scrutinee: scrutinee.internID,
                motive: motive.internID,
                cases: Dictionary(uniqueKeysWithValues: cases.map { ($0.key, $0.value.internID) })
            )
        case .localLet(let hint, let type, let value, let body):
            self = .localLet(
                hint: hint,
                type: type.internID,
                value: value.internID,
                body: body.internID
            )
        }
    }

    var kind: Term.Kind {
        switch self {
        case .variable(let name):
            return .variable(name)
        case .boundVariable(let index):
            return .boundVariable(index)
        case .hole(let name):
            return .hole(name)
        case .constant(let name, let levels):
            return .constant(name: name, levels: levels)
        case .universe(let level):
            return .universe(level)
        case .prop:
            return .prop
        case .pi(let hint, let type, let body):
            return .pi(hint: hint, type: Term(internID: type), body: Term(internID: body))
        case .sigma(let hint, let type, let body):
            return .sigma(hint: hint, type: Term(internID: type), body: Term(internID: body))
        case .abstraction(let hint, let type, let body):
            return .abstraction(hint: hint, type: Term(internID: type), body: Term(internID: body))
        case .pair(let fst, let snd):
            return .pair(fst: Term(internID: fst), snd: Term(internID: snd))
        case .projection(let term, let index):
            return .projection(term: Term(internID: term), index: index)
        case .application(let function, let argument):
            return .application(function: Term(internID: function), argument: Term(internID: argument))
        case .inductive(let name, let type):
            return .inductive(name: name, type: Term(internID: type))
        case .constructor(let name, let inductiveName, let type):
            return .constructor(name: name, inductiveName: inductiveName, type: Term(internID: type))
        case .match(let scrutinee, let motive, let cases):
            return .match(
                scrutinee: Term(internID: scrutinee),
                motive: Term(internID: motive),
                cases: Dictionary(uniqueKeysWithValues: cases.map { ($0.key, Term(internID: $0.value)) })
            )
        case .localLet(let hint, let type, let value, let body):
            return .localLet(
                hint: hint,
                type: Term(internID: type),
                value: Term(internID: value),
                body: Term(internID: body)
            )
        }
    }
}

// MARK: - Hash-cons key

/// Hashable/equatable wrapper around ``Term/Kind`` used solely as the arena's dictionary
/// key. Equality/hashing of child `Term`s is O(1) (interned id comparison) — never a deep
/// structural walk — which is exactly what keeps `intern` O(1) amortized.
private struct InternKey: Hashable {
    let storage: TermKindStorage

    static func == (lhs: InternKey, rhs: InternKey) -> Bool {
        TermKindStorage.structurallyEqual(lhs.storage, rhs.storage)
    }

    func hash(into hasher: inout Hasher) {
        storage.hash(into: &hasher)
    }
}

extension TermKindStorage {

    fileprivate static func structurallyEqual(_ lhs: TermKindStorage, _ rhs: TermKindStorage) -> Bool {
        switch (lhs, rhs) {
        case (.variable(let l), .variable(let r)):
            return l == r
        case (.boundVariable(let l), .boundVariable(let r)):
            return l == r
        case (.hole(let l), .hole(let r)):
            return l == r
        case (.constant(let ln, let ll), .constant(let rn, let rl)):
            return ln == rn && ll == rl
        case (.universe(let l), .universe(let r)):
            return l == r
        case (.prop, .prop):
            return true
        case (.pi(_, let lt, let lb), .pi(_, let rt, let rb)):
            return lt == rt && lb == rb
        case (.sigma(_, let lt, let lb), .sigma(_, let rt, let rb)):
            return lt == rt && lb == rb
        case (.abstraction(_, let lt, let lb), .abstraction(_, let rt, let rb)):
            return lt == rt && lb == rb
        case (.pair(let lf, let ls), .pair(let rf, let rs)):
            return lf == rf && ls == rs
        case (.projection(let lt, let li), .projection(let rt, let ri)):
            return lt == rt && li == ri
        case (.application(let lf, let la), .application(let rf, let ra)):
            return lf == rf && la == ra
        case (.inductive(let ln, let lt), .inductive(let rn, let rt)):
            return ln == rn && lt == rt
        case (.constructor(let ln, let li, let lt), .constructor(let rn, let ri, let rt)):
            return ln == rn && li == ri && lt == rt
        case (.match(let ls, let lm, let lc), .match(let rs, let rm, let rc)):
            guard ls == rs, lm == rm, lc.count == rc.count else { return false }
            for (branchName, lv) in lc {
                guard let rv = rc[branchName], lv == rv else { return false }
            }
            return true
        case (.localLet(_, let lt, let lv, let lb), .localLet(_, let rt, let rv, let rb)):
            return lt == rt && lv == rv && lb == rb
        default:
            return false
        }
    }

    fileprivate func hash(into hasher: inout Hasher) {
        switch self {
        case .variable(let name):
            hasher.combine(0)
            hasher.combine(name)
        case .boundVariable(let index):
            hasher.combine(9)
            hasher.combine(index)
        case .hole(let name):
            hasher.combine(1)
            hasher.combine(name)
        case .constant(let name, let levels):
            hasher.combine(12)
            hasher.combine(name)
            for level in levels {
                hasher.combine(level)
            }
        case .universe(let level):
            hasher.combine(2)
            hasher.combine(level)
        case .prop:
            hasher.combine(11)
        case .pi(_, let type, let body):
            hasher.combine(3)
            hasher.combine(type)
            hasher.combine(body)
        case .sigma(_, let type, let body):
            hasher.combine(13)
            hasher.combine(type)
            hasher.combine(body)
        case .abstraction(_, let type, let body):
            hasher.combine(4)
            hasher.combine(type)
            hasher.combine(body)
        case .pair(let fst, let snd):
            hasher.combine(14)
            hasher.combine(fst)
            hasher.combine(snd)
        case .projection(let term, let index):
            hasher.combine(15)
            hasher.combine(term)
            hasher.combine(index)
        case .application(let function, let argument):
            hasher.combine(5)
            hasher.combine(function)
            hasher.combine(argument)
        case .inductive(let name, let type):
            hasher.combine(6)
            hasher.combine(name)
            hasher.combine(type)
        case .constructor(let name, let inductiveName, let type):
            hasher.combine(7)
            hasher.combine(name)
            hasher.combine(inductiveName)
            hasher.combine(type)
        case .localLet(_, let type, let value, let body):
            hasher.combine(10)
            hasher.combine(type)
            hasher.combine(value)
            hasher.combine(body)
        case .match(let scrutinee, let motive, let cases):
            hasher.combine(8)
            hasher.combine(scrutinee)
            hasher.combine(motive)
            var casesHash = 0
            for (branchName, branch) in cases {
                var branchHasher = hasher
                branchHasher.combine(branchName)
                branchHasher.combine(branch)
                casesHash ^= branchHasher.finalize()
            }
            hasher.combine(casesHash)
        }
    }
}
