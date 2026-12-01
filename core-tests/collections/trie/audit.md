# Byte trie conformance

`Trie<V>` supports exact byte keys, longest-prefix lookup and subtree enumeration.
An empty slice denotes the root. Removing a stored prefix preserves its
descendants. Structural links remain allocated for reuse.

The complete source owner passes the release semantic checker. All 20 unit,
property, integration and regression functions run in the source interpreter and
again after VBC serialization and validation. Public client coverage includes
zero and 255 byte labels, a fallback to the empty key, replacing a stored value,
and removing a terminal while its sibling moves to the vacated value slot.
A non-Clone payload is destroyed exactly once at each ownership boundary.

A separate 2048-byte client inserts a key, enumerates from the root, checks all
returned bytes and removes the key. It completes in both VMs and on macOS arm64
with list-backed keys. The native compiler can reject fixed-array keys while
producing a byte slice (T1782). A separate list-backed client faults in
`Trie.longest_prefix` after populating several related keys (T3882).
