// proof of natural deduction rules from the BHK interpretation of connectives

constant symbol Prop : TYPE;

builtin "Prop" ≔ Prop;

// interpretation of propositions in TYPE

injective symbol π : Prop → TYPE; // `p

builtin "Prf" ≔ π;

// implication

constant symbol ⇒ : Prop → Prop → Prop; // =>

notation ⇒ infix right 5;

builtin "imp" ≔ ⇒;

rule π ($p ⇒ $q) ↪ π $p → π $q;

symbol ⇒ᵢ [p q] : (π p → π q) → π (p ⇒ q) ≔
begin
  assume p q hpq; refine hpq
end;

symbol ⇒ₑ [p q] : π (p ⇒ q) → (π p → π q) ≔
begin
  assume p q hpq hp; refine hpq hp
end;

assert p q (hpq:π(p ⇒ q)) (hp:π p) ⊢ ⇒ₑ (⇒ᵢ hpq) hp ≡ hpq hp;

opaque ⇒ᵢ;
opaque ⇒ₑ;

// true

constant symbol ⊤ : Prop; // \top

builtin "top" ≔ ⊤;

rule π ⊤ ↪ Π r, π (r ⇒ r);

opaque symbol ⊤ᵢ : π ⊤ ≔ begin assume r h; refine h end;

// false

constant symbol ⊥ : Prop; // \bot

builtin "bot" ≔ ⊥;

rule π ⊥ ↪ Π r, π r;

opaque symbol ⊥ₑ [p] : π ⊥ → π p ≔
begin
  assume p h; refine h p
end;

// negation

symbol ¬ p ≔ p ⇒ ⊥; // ~~ or \neg

notation ¬ prefix 35;

builtin "not" ≔ ¬;

// conjunction

constant symbol ∧ : Prop → Prop → Prop; // /\ or \wedge

notation ∧ infix right 7;

builtin "and" ≔ ∧;

rule π ($p ∧ $q) ↪ Π r, π (($p ⇒ $q ⇒ r) ⇒ r);

symbol ∧ᵢ [p q] : π p → π q → π (p ∧ q) ≔
begin
  assume p q hp hq r hpqr; refine hpqr hp hq
end;

symbol ∧ₑ₁ [p q] : π (p ∧ q) → π p ≔
begin
  assume p q hpq; refine hpq p _; assume hp hq; refine hp
end;

symbol ∧ₑ₂ [p q] : π (p ∧ q) → π q ≔
begin
  assume p q hpq; refine hpq q _; assume hp hq; refine hq
end;

assert p q (hp:π p) (hq:π q) ⊢ ∧ₑ₂ (∧ᵢ hp hq) ≡ hq;
assert p q (hp:π p) (hq:π q) ⊢ ∧ₑ₁ (∧ᵢ hp hq) ≡ hp;

opaque ∧ᵢ;
opaque ∧ₑ₁;
opaque ∧ₑ₂;

// disjunction

constant symbol ∨ : Prop → Prop → Prop; // \/ or \vee

notation ∨ infix right 6;

builtin "or" ≔ ∨;

rule π ($p ∨ $q) ↪ Π r, π (($p ⇒ r) ⇒ ($q ⇒ r) ⇒ r);

symbol ∨ᵢ₁ [p q] : π p → π (p ∨ q) ≔
begin
  assume p q hp r hpr hqr; refine hpr hp
end;

symbol ∨ᵢ₂ [p q] : π q → π (p ∨ q) ≔
begin
  assume p q hq r hpr hqr; refine hqr hq
end;

symbol ∨ₑ [p q r] : π (p ∨ q) → (π p → π r) → (π q → π r) → π r ≔
begin
  assume p q r hpq hpr hqr; refine hpq r hpr hqr
end;

assert p q r (hp:π p) (hq:π q) (hpr:π p → π r) (hqr:π q → π r) ⊢
  ∨ₑ (∨ᵢ₁ hp) hpr hqr ≡ hpr hp;
assert p q r (hp:π p) (hq:π q) (hpr:π p → π r) (hqr:π q → π r) ⊢
  ∨ₑ (∨ᵢ₂ hq) hpr hqr ≡ hqr hq;

opaque ∨ᵢ₁;
opaque ∨ᵢ₂;
opaque ∨ₑ;

// Universal quantification

require open Stdlib.Set;

constant symbol ∀ [a] : (τ a → Prop) → Prop; // !! or \forall

builtin "all" ≔ ∀;

notation ∀ quantifier;

rule π (`∀ x, $f.[x]) ↪ Π x, π $f.[x];

symbol ∀ᵢ [a p]: (Π x:τ a, π (p x)) → π (`∀ x, p x) ≔
begin
  assume a p h x; refine h x
end;

symbol ∀ₑ [a p]: π (`∀ x, p x) → Π x:τ a, π (p x) ≔
begin
  assume a p h x; refine h x
end;

assert a p (h: Π x:τ a, π (p x)) x ⊢ ∀ₑ (∀ᵢ h) x ≡ h x;

opaque ∀ᵢ;
opaque ∀ₑ;

// Existential quantification

constant symbol ∃ [a] : (τ a → Prop) → Prop; // ?? or \exists

builtin "ex" ≔ ∃;

notation ∃ quantifier;

rule π (`∃ x, $p.[x]) ↪ Π r, π ((`∀ x, $p.[x] ⇒ r) ⇒ r);

symbol ∃ᵢ [a p] (x:τ a) : π (p x) → π (`∃ x, p x) ≔
begin
  assume a p x hpx r hpr; refine hpr x hpx; 
end;

symbol ∃ₑ [a p] : π (`∃ x, p x) → Π [q], (Π x:τ a, π (p x) → π q) → π q
≔ begin
  assume a p hexp q hpq; refine hexp q hpq
end;

assert a p (x:τ a) (hpx:π (p x)) q (h:Π x:τ a, π(p x) → π q)
⊢ ∃ₑ (∃ᵢ x hpx) h ≡ h x hpx;

opaque ∃ᵢ;
opaque ∃ₑ;
