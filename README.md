[Lambdapi](https://github.com/Deducteam/lambdapi) Standard library
==================================================================

- `BHK`: proof of natural deduction rules from the BHK interpretation of connectives
- `Bool`: booleans
- `Classic`: classical logic
- `Comp`: comparison datatype
- `Conj`: varyadic conjunction
- `Coprod`: disjoint sum
- `DepProd`: dependent pairs
- `Diaconescu`: proof of excluded middle from choice
- `Disj`: varyadic disjunction
- `Epsilon`: Hilbert choice operator
- `Eq`: polymorphic Leibniz equality
- `ExtraRules`: additional rewrite rules derived from proved equalities
- `FOL`: polymorphic first-order logic
- `FunExt`: functional extensionality
- `HOL`: higher-order logic
- `Impred`: impredicativity (quantification on propositions)
- `List`: polymorphic lists
- `N`: binary natural numbers
- `NaryFun`: n-ary functions and relations
- `Nat`: unary natural numbers
- `Option`: option type
- `Poly`: rank-1 predicative polymorphism
- `PolyEpsilon`: Hilbert choice operator on sets
- `Pos`: positive binary integers
- `Prod`: Cartesian product
- `Prop`: propositional logic
- `PropExt`: propositional extensionality
- `Quotient`: quotient types
- `QuotientExample`: example of quotient type
- `Set`: type of type codes
- `String`: builtin string type
- `Subset`: subset types
- `Tactic`: tactic type
- `Transport`: transport
- `Univ`: universes
- `Z`: binary integers

The libraries on natural numbers and polymorphic lists follow the
corresponding Rocq SSReflect libraries [ssrnat.v](https://github.com/math-comp/math-comp/blob/master/mathcomp/ssreflect/ssrnat.v)
and [seq.v](https://github.com/math-comp/math-comp/blob/master/mathcomp/ssreflect/seq.v). The library on integers follow the one of the Rocq standard library.

Installation with Opam
----------------------

```
opam repository -a --set-default add lambdapi https://github.com/deducteam/opam-lambdapi-repository.git # once
opam install lambdapi-stdlib
```

Usage in Lambdapi
-----------------

```
require open Stdlib.Nat;
```

Compilation from the sources
----------------------------

```
opam install --deps-only . # once
make
```

Installation from the sources
-----------------------------

```
opam install .
```

Automatic translation to Rocq
-----------------------------

Requirement: lambdapi commit >= 1b62343b > 4.0.0 (5 December 2026)

```
cd rocq
make
```

See [rocq/README.md](https://github.com/Deducteam/lambdapi-stdlib/tree/rocq/rocq) for more details.

Automatic translation to Lean
-----------------------------

Requirement: lambdapi commit >= 1b62343b > 4.0.0 (5 December 2026)

```
cd lean
make
```

See [lean/README.md](https://github.com/Deducteam/lambdapi-stdlib/tree/lean/lean) for more details.
