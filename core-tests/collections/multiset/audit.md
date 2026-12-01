# Multiset conformance

`Multiset<T>` stores each distinct key in a `Map<T, Int>`. Its cached cardinality equals the sum of all positive counts.

## Interpreter coverage

The unit, property, integration, regression and ownership suites exercise insertion, borrowed removal, zero and negative multiplicities, complete eviction, clear, both array constructors, collision handling and the four count-wise algebra operations. They also check distinct and counted iteration, subset relations and fallible capacity overflow.

The ownership tests use distinct affine keys with equal hashes and observable destructors. They check the lifetime of a borrowed query, duplicate keys and discarded nonpositive pairs. If a retain predicate throws, entries already removed stay removed and cardinality still equals the sum of the survivors.

## Native execution

On macOS, adding three occurrences of an affine key already present twice can return an incorrect multiplicity. The public source and restored VBC return five. The caller's guard reports the failing second insertion before any subsequent access.
