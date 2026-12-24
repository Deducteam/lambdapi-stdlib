All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/),
and this project adheres to [Semantic Versioning](https://semver.org/).

## Unrelease

### Added
- rocq/ sub-directory: automatic translation to Rocq
- lean/ sub-directory: automatic translation to Lean
- N.lp: binary natural numbers
- Poly: rank-1 polymorphic type schemes and quantification over types
- PolyEpsilon: a type-level choice operator and its specification
- Conj: conj_transform for transforming an indexed conjunct
- Eq: dependent induction principle
- Transport (previously in DepProd)

### Changed
- PropExt: renamed a few lemmas, and removed a few equational lemmas that were instances of other lemmas (#89)
- Z: definition of sign renamed into sgn (return 0 on 0), and changed the definitions of ≤, <, >, ≥ to something of the form (istrue _)

### Fixed
- Nat: added missing proofs of a few lemmas (Odd2, even_spec, odd_spec)

## 2.0.0 (2026-11-07)

### Added

- Pos: builtins for parsing decimal numbers
- Univ: universe levels for Set and Prop
- Quotient: quotient types
- NaryFun: n-ary functions and relations
- Bool: imp, xorb, not_inj and theorems on if-then-else
- Epsilon: εₑ
- List: foldl, foldr, All, mergesort and its correctness
- Nat: parity, div2, shifts, bitwise operations and strong induction
- Pos: theorems on multiplication
- Prod: theorems on the Cartesian product
- Coprod: the co-Cartesian product (disjoint sum)
- Subset: subset types
- DepProd: dependent products and transport
- Z: theorems on multiplication, power and comparison

### Changed

- Changed rewrite rules to be in line with the Rocq standard library.
- Moved rules not in line with Rocq to the module ExtraRules.

## 1.4.0 (2026-07-07)

### Added

- Conj: theorems for structural operations on the level of nary conjunctions 
- Disj: theorems for structural operations on the level of nary disjunctions
- List: ⊆, rem_nth, undup_first, and related theorems

### Fixed

- definition of Pos.mul

## 1.3.1 (2025-11-25)

### Fixed

- declare theorems as opaque symbols

## 1.3.0 (2025-08-01)

### Added

- FunExt: axiom for functional extensionality
- PropExt: axiom for propositional extensionality and related theorems
- Prod: Cartesian product (extracted from Set)
- Option: polymorphic option type
- String: builtin string type
- Tactic: tactic type for the eval tactic
- Comp: isLe and isGe
- List: mem_tail, nths and related properties
- Bool: istrue=true

### Changed

- Set: moved Cartesian product to separate Prod file, pairing constructor renamed as "‚"

## 1.2.0 (2025-02-04)

### Added

- HOL: Set constructor ⤳ for quantifying over function types
- Impred: Set constructor o for quantifying over propositions
- Epsilon: Hilbert's ε operator
- List: add iota and indexes
- Set: add ι:Set and an axiom el:Π a,τ a saying that every set is non-empty 
- Pos, Z: add printing to decimal notation

### Changed

- Z: rename × into *, and ~ into —
- Z: add parsing from decimal notation
- Nat: rename 0 into _0, and -1 into ∸1
- Bool: declare istrue as injective

### Fixed

- Z: missing notation for ≥

## 1.1.0 (2024-06-21)

- Classic: classical logic
- Prop: rename top into ⊤ᵢ
- FOL: declare more arguments of ∃ᵢ and ∃ₑ implicit

## 1.0.0 (2023-10-19)

- Z: integers (Quentin Garchery)

## 0.0.0 (2022-01-27)

- Nat, List: natural numbers and lists (Quentin Buzet)
