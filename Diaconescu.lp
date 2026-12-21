// proof of excluded middle from choice

/* Proof of the excluded middle from Hilbert's choice operator, in the style
   of Diaconescu's theorem, but using subset types instead of propositional
   and functional extensionality.

Given a proposition p, let S ≔ {b:bool | b = true ∨ p}, which is non-empty
since it contains true, and let e:S be an element of S chosen by ε so that
e = false if there is such an element in S. Since e is a boolean:
- either e = false and, since e ∈ S, we have false = true ∨ p, hence p;
- or e = true and, then, we have ¬ p since, if p holds, then false ∈ S, hence
  e = false by definition of ε. */

require open Stdlib.Bool Stdlib.Epsilon Stdlib.Subset;

symbol S_pred p (b:τ bool) ≔ b = true ∨ p;

opaque symbol S_non_empty p : π (`∃ b, S_pred p b) ≔
begin
  assume p; apply ∃ᵢ true; apply ∨ᵢ₁; reflexivity
end;

symbol S p ≔ subset (S_pred p) (S_non_empty p);

symbol is_false p (x:τ (S p)) ≔ elt x = false;

opaque symbol em p : π (p ∨ ¬ p) ≔
begin
  assume p; apply ∨ₑ (case_𝔹 (elt (ε (is_false p))))
  { assume e=true; apply ∨ᵢ₂; assume hp; apply true≠false;
    rewrite left e=true; apply εᵢ (is_false p);
    refine ∃ᵢ (mk false (∨ᵢ₂ hp)) _; reflexivity }
  { assume e=false; apply ∨ᵢ₁; apply ∨ₑ (prf (ε (is_false p)))
    { assume h; apply ⊥ₑ; apply false≠true; rewrite left e=false; apply h }
    { assume hp; apply hp } }
end;
