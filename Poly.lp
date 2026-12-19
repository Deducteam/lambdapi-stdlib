// rank-1 predicative polymorphism

// from: A modular construction of type theories,
// https://doi.org/10.46298/lmcs-19(1:12)2023, §§3.17–3.18

require open Stdlib.Set Stdlib.Prop;

// Lambdapi type for representing type schemes
constant symbol Scheme : TYPE;
symbol τₛ : Scheme → TYPE;

// Scheme constructor for non-polymorphic types
constant symbol ↑ : Set → Scheme;
rule τₛ (↑ $a) ↪ τ $a;

// Scheme constructor for polymorphic types
constant symbol ∀ₛ : (Set → Scheme) → Scheme;
notation ∀ₛ quantifier;
rule τₛ (∀ₛ $s) ↪ Π a : Set, τₛ ($s a);

// Prop constructor for building propositions quantifying on sets
constant symbol ∀ₚ : (Set → Prop) → Prop;
notation ∀ₚ quantifier;
rule π (∀ₚ $p) ↪ Π a : Set, π ($p a);
