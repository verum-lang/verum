# QPACK field-section decoder

The stateless decoder tests cover all six error variants, static-table
lookups, invalid indices, rejecting dynamic references without a table,
and rejecting unrepresentable UTF-8 in literal names and values.
The HTTP/3 QPACK tests exercise the shared decoder with a dynamic table.
