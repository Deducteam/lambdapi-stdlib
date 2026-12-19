// Hilbert choice operator on types

require open Stdlib.Poly;

symbol εₚ : (Set → Prop) → Set;
symbol εₚᵢ (q : Set → Prop) : π (¬ (`∀ₚ a, ¬ (q a))) → π (q (εₚ q));

opaque symbol εₚₑ (p: Set → Prop) : π (p (εₚ p)) → π (¬ `∀ₚ a, ¬ p a) ≔
begin
  assume p h0 h1; refine h1 (εₚ p) h0;
end;
