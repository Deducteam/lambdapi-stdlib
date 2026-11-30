Translation of Lambdapi Stdlib to Rocq
--------------------------------------

To translate the Lambdapi Stdlib to Rocq, simply do: `make`.

How does it work?
-----------------

The Lambdapi `export -o stt_rocq` command works on the user input
syntax: terms are not elaborated before translation (for efficiency
reason). Since the Lambdapi Stdlib library uses implicit arguments and
tactics, we need to elaborate terms and proofs first to be able to
translate them. We therefore proceed as follows:

1) we remove the "opaque" keywords (for the proofs to be kept in signatures),
2) we translate the obtained lp files to fully elaborated dk files using the lambdapi command `export -o dk`,
3) we translate dk files to rocq files using the Lambdapi command `export -o raw_rocq`.

These intermediate steps could be removed in the future by having
Lambdapi directly translate lp files to rocq after elaboration.

In the translation from Lambdapi to Dedukti, Lambdapi identifiers that
are invalid in Dedukti get enclosed between `{|` and `|}`.

The translation of Dedukti files to Rocq files is done with the help of the following files:

- `encoding.lp`: describing the symbols used to encode higher-order logic,

- `mapping.v`: Rocq file exporting the Rocq libraries that are
  necessary to check the generated Rocq files, and providing idiomatic
  Rocq definitions of a number of Dedukti types and functions that are
  not already defined in the Rocq Corelib or Stdlib;

- `mapping.lp`: describing how some Dedukti symbols are replaced by
  Rocq symbols defined in the Rocq Corelib or Stdlib, or in
  `mapping.v`.

- `renaming.lp`: for renaming Dedukti identifiers that are invalid in Rocq to valid Rocq identifiers.
