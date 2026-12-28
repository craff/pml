# TODO

## Compiler

- Warning when a representation is degraded: a function, a block or an array that
  receives several representations uses a more general one (two registers and a test,
  numbers in blocks, elements of an array that are not packed). The warning should give
  the position of what is degraded, and of the values that have different
  representations. The user could then add a copy (of the function or of the data), so
  that each copy has only one representation.
