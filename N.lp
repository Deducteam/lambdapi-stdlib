// binary natural numbers

// following Rocq stdlib
require open Stdlib.Nat Stdlib.Comp Stdlib.Pos;
require Stdlib.Nat as Nat;
require Stdlib.Pos as Pos;

inductive N : TYPE ≔
| N0 : N
| Npos : ℙ → N;

// set code for N

constant symbol 𝕟2 : Set;

rule τ 𝕟2 ↪ N;

// boolean functions for testing head constructor

symbol isN0 : N → 𝔹;

rule isN0 N0       ↪ true
with isN0 (Npos _) ↪ false;

symbol isNpos : N → 𝔹;

rule isNpos N0       ↪ false
with isNpos (Npos _) ↪ true;

// Discriminate constructors

opaque symbol Npos≠N0 [p] : π (Npos p ≠ N0) ≔
begin
  assume p h; refine ind_eq h (λ x, istrue(isN0 x)) ⊤ᵢ
end;

opaque symbol N0≠Npos [p] : π (N0 ≠ Npos p) ≔
begin
  assume p h; apply @Npos≠N0 p; symmetry; apply h
end;

opaque symbol caseN0 x : π (x = N0 ∨ x ≠ N0) ≔
begin
  induction
  { apply ∨ᵢ₁; reflexivity }
  { assume p; apply ∨ᵢ₂; refine Npos≠N0 }
end;

// Constructors are injective

symbol projNpos : N → ℙ;

rule projNpos (Npos $p) ↪ $p
with projNpos N0 ↪ H;

opaque symbol Npos_inj p q : π (Npos p = Npos q) → π (p = q) ≔
begin
  assume p q h; apply feq projNpos h
end;

// Successor function

symbol succ : N → N;

rule succ N0 ↪ Npos H
with succ (Npos $p) ↪ Npos (Pos.succ $p);

opaque symbol succ≠N0 x : π (succ x ≠ N0) ≔
begin
  induction { refine Npos≠N0 } { assume p; refine Npos≠N0 }
end;

// Predecessor function

symbol pos_pred_N : ℙ → N;

rule pos_pred_N H      ↪ N0
with pos_pred_N (O $p) ↪ Npos (pos_pred_double $p)
with pos_pred_N (I $p) ↪ Npos (O $p);

opaque symbol pos_pred_N_succ p : π (pos_pred_N (Pos.succ p) = Npos p) ≔
begin
  induction
  { assume p h; simplify; rewrite pos_pred_double_succ; reflexivity }
  { reflexivity }
  { reflexivity }
end;

symbol pred : N → N;

rule pred N0 ↪ N0
with pred (Npos $p) ↪ pos_pred_N $p;

opaque symbol pred_succ x : π (pred (succ x) = x) ≔
begin
  induction { reflexivity } { assume p; refine pos_pred_N_succ p }
end;

opaque symbol succ_pred x : π (x ≠ N0 ⇒ succ (pred x) = x) ≔
begin
  induction
  { assume h; apply ⊥ₑ; apply h; reflexivity }
  { induction
    { assume p h i; reflexivity }
    { assume p h i; simplify; rewrite succ_pos_pred_double;
      reflexivity }
    { assume i; reflexivity } }
end;

opaque symbol succ_inj x y : π (succ x = succ y) → π (x = y) ≔
begin
  assume x y h; rewrite left pred_succ x; rewrite left pred_succ y;
  rewrite h; reflexivity
end;

// Doubling functions

symbol double : N → N;

rule double N0 ↪ N0
with double (Npos $p) ↪ Npos (O $p);

symbol succ_double : N → N;

rule succ_double N0 ↪ Npos H
with succ_double (Npos $p) ↪ Npos (I $p);

symbol pred_double : N → N; // truncated: pred_double N0 = N0

rule pred_double N0 ↪ N0
with pred_double (Npos $p) ↪ Npos (pos_pred_double $p);

// Division by 2

symbol div2 : N → N;

rule div2 N0 ↪ N0
with div2 (Npos H) ↪ N0
with div2 (Npos (O $p)) ↪ Npos $p
with div2 (Npos (I $p)) ↪ Npos $p;

opaque symbol div2_double x : π (div2 (double x) = x) ≔
begin
  induction { reflexivity } { assume p; reflexivity }
end;

opaque symbol div2_succ_double x : π (div2 (succ_double x) = x) ≔
begin
  induction { reflexivity } { assume p; reflexivity }
end;

// Interpretation of N in ℕ

symbol nat : N → ℕ;

rule nat N0 ↪ _0
with nat (Npos $p) ↪ Pos.nat $p;

assert ⊢ nat (Npos (O (I H))) ≡ Nat._6;

opaque symbol natS x : π (nat (succ x) = nat x +1) ≔
begin
  induction { reflexivity } { assume p; refine Pos.natS p }
end;

opaque symbol nat=0 x : π (nat x = _0) → π (x = N0) ≔
begin
  induction
  { assume h; reflexivity }
  { assume p h; apply ⊥ₑ; apply nat≠0 p h }
end;

opaque symbol nat_inj [x y] : π (nat x = nat y) → π (x = y) ≔
begin
  induction
  { assume y h; symmetry; apply nat=0 y; symmetry; apply h }
  { assume p; induction
    { assume h; apply ⊥ₑ; apply nat≠0 p h }
    { assume q h; apply feq Npos; apply Pos.nat_inj h } }
end;

opaque symbol nat_surj n : π (`∃ x, nat x = n) ≔
begin
  assume n; apply ∨ₑ (casen n)
  { assume h; apply ∃ᵢ N0; symmetry; apply h }
  { assume h; apply ∃ₑ (Pos.nat_surj h); assume p i;
    apply ∃ᵢ (Npos p); apply i }
end;

// Conversion from ℕ

symbol of_nat : ℕ → N;

rule of_nat _0 ↪ N0
with of_nat ($n +1) ↪ succ (of_nat $n);

assert ⊢ of_nat Nat._6 ≡ Npos (O (I H));

opaque symbol nat_of_nat n : π (nat (of_nat n) = n) ≔
begin
  induction
  { reflexivity }
  { assume n h; simplify; rewrite natS; rewrite h; reflexivity }
end;

opaque symbol of_nat_nat x : π (of_nat (nat x) = x) ≔
begin
  assume x; apply nat_inj; apply nat_of_nat
end;

// ℕ-like Induction Principle

opaque symbol ind_Peano p :
  π (p N0) → (Π x, π (p x) → π (p (succ x))) → Π x, π (p x) ≔
begin
  assume p p0 psucc;
  induction
  { apply p0 }
  { refine Pos.ind_Peano (λ q, p (Npos q)) _ _
    { apply psucc N0 p0 }
    { assume q h; apply psucc (Npos q) h } }
end;

// Addition

symbol add : N → N → N;

rule add N0 $y ↪ $y
with add $x N0 ↪ $x
with add (Npos $p) (Npos $q) ↪ Npos (Pos.add $p $q);

opaque symbol add0n x : π (add N0 x = x) ≔
begin reflexivity end;

opaque symbol addn0 x : π (add x N0 = x) ≔
begin
  induction { reflexivity } { assume p; reflexivity }
end;

opaque symbol nat_add x y : π (nat (add x y) = nat x + nat y) ≔
begin
  induction
  { reflexivity }
  { assume p; induction
    { simplify; rewrite Nat.addn0; reflexivity }
    { assume q; refine Pos.nat_add p q } }
end;

opaque symbol add_succ x y : π (add (succ x) y = succ (add x y)) ≔
begin
  induction
  { induction
    { reflexivity }
    { assume q; simplify; rewrite addHn; reflexivity } }
  { assume p; induction
    { reflexivity }
    { assume q; simplify; rewrite Pos.add_succ; reflexivity } }
end;

opaque symbol add_succ_right x y : π (add x (succ y) = succ (add x y)) ≔
begin
  induction
  { reflexivity }
  { assume p; induction
    { simplify; rewrite addnH; reflexivity }
    { assume q; simplify; rewrite Pos.add_succ_right; reflexivity } }
end;

opaque symbol add_com x y : π (add x y = add y x) ≔
begin
  induction
  { assume y; rewrite addn0; reflexivity }
  { assume p; induction
    { reflexivity }
    { assume q; simplify; rewrite Pos.add_com; reflexivity } }
end;

opaque symbol add_assoc x y z : π (add (add x y) z = add x (add y z)) ≔
begin
  induction
  { reflexivity }
  { assume p; induction
    { reflexivity }
    { assume q; induction
      { reflexivity }
      { assume r; simplify; rewrite Pos.add_assoc; reflexivity } } }
end;

opaque symbol add=0 x y : π (add x y = N0) → π (x = N0 ∧ y = N0) ≔
begin
  induction
  { assume y h; apply ∧ᵢ { reflexivity } { apply h } }
  { assume p; induction
    { assume h; apply ⊥ₑ; apply Npos≠N0 h }
    { assume q h; apply ⊥ₑ; apply Npos≠N0 h } }
end;

// Truncated subtraction

inductive mask : TYPE ≔
| IsNul : mask
| IsPos : ℙ → mask
| IsNeg : mask;

// set code for mask

constant symbol msk : Set;

rule τ msk ↪ mask;

symbol double_mask : mask → mask;

rule double_mask IsNul      ↪ IsNul
with double_mask (IsPos $p) ↪ IsPos (O $p)
with double_mask IsNeg      ↪ IsNeg;

symbol succ_double_mask : mask → mask;

rule succ_double_mask IsNul      ↪ IsPos H
with succ_double_mask (IsPos $p) ↪ IsPos (I $p)
with succ_double_mask IsNeg      ↪ IsNeg;

symbol double_pred_mask : ℙ → mask;

rule double_pred_mask (I $p) ↪ IsPos (O (O $p))
with double_pred_mask (O $p) ↪ IsPos (O (pos_pred_double $p))
with double_pred_mask H      ↪ IsNul;

// sub_mask p q computes p - q, sub_mask_carry p q computes p - q - 1

symbol sub_mask : ℙ → ℙ → mask;
symbol sub_mask_carry : ℙ → ℙ → mask;

rule sub_mask (I $p) (I $q) ↪ double_mask (sub_mask $p $q)
with sub_mask (I $p) (O $q) ↪ succ_double_mask (sub_mask $p $q)
with sub_mask (I $p) H      ↪ IsPos (O $p)
with sub_mask (O $p) (I $q) ↪ succ_double_mask (sub_mask_carry $p $q)
with sub_mask (O $p) (O $q) ↪ double_mask (sub_mask $p $q)
with sub_mask (O $p) H      ↪ IsPos (pos_pred_double $p)
with sub_mask H      H      ↪ IsNul
with sub_mask H      (I _)  ↪ IsNeg
with sub_mask H      (O _)  ↪ IsNeg;

rule sub_mask_carry (I $p) (I $q) ↪ succ_double_mask (sub_mask_carry $p $q)
with sub_mask_carry (I $p) (O $q) ↪ double_mask (sub_mask $p $q)
with sub_mask_carry (I $p) H      ↪ IsPos (pos_pred_double $p)
with sub_mask_carry (O $p) (I $q) ↪ double_mask (sub_mask_carry $p $q)
with sub_mask_carry (O $p) (O $q) ↪ succ_double_mask (sub_mask_carry $p $q)
with sub_mask_carry (O $p) H      ↪ double_pred_mask $p
with sub_mask_carry H      _      ↪ IsNeg;

opaque symbol sub_mask_diag p : π (sub_mask p p = IsNul) ≔
begin
  induction
  { assume p h; simplify; rewrite h; reflexivity }
  { assume p h; simplify; rewrite h; reflexivity }
  { reflexivity }
end;

symbol mask_to_N : mask → N;

rule mask_to_N IsNul      ↪ N0
with mask_to_N (IsPos $p) ↪ Npos $p
with mask_to_N IsNeg      ↪ N0;

symbol sub : N → N → N;

rule sub N0 _ ↪ N0
with sub $x N0 ↪ $x
with sub (Npos $p) (Npos $q) ↪ mask_to_N (sub_mask $p $q);

// Check that 12 - 5 = 7, 5 - 12 = 0 and 790 - 364 = 426
assert ⊢ sub (Npos (O (O (I H)))) (Npos (I (O H))) ≡ Npos (I (I H));
assert ⊢ sub (Npos (I (O H))) (Npos (O (O (I H)))) ≡ N0;
assert ⊢ sub (Npos (O (I (I (O (I (O (O (O (I H))))))))))
             (Npos (O (O (I (I (O (I (I (O H)))))))))
  ≡ Npos (O (I (O (I (O (I (O (I H))))))));

opaque symbol sub0n x : π (sub N0 x = N0) ≔
begin reflexivity end;

opaque symbol subn0 x : π (sub x N0 = x) ≔
begin
  induction { reflexivity } { assume p; reflexivity }
end;

opaque symbol subnn x : π (sub x x = N0) ≔
begin
  induction
  { reflexivity }
  { assume p; simplify; rewrite sub_mask_diag; reflexivity }
end;

// Multiplication

symbol mul : N → N → N;

rule mul N0 _ ↪ N0
with mul _ N0 ↪ N0
with mul (Npos $p) (Npos $q) ↪ Npos (Pos.mul $p $q);

opaque symbol mul0n x : π (mul N0 x = N0) ≔
begin reflexivity end;

opaque symbol muln0 x : π (mul x N0 = N0) ≔
begin
  induction { reflexivity } { assume p; reflexivity }
end;

opaque symbol mul1n x : π (mul (Npos H) x = x) ≔
begin
  induction { reflexivity } { assume p; reflexivity }
end;

opaque symbol muln1 x : π (mul x (Npos H) = x) ≔
begin
  induction
  { reflexivity }
  { assume p; simplify; rewrite mul_H_right; reflexivity }
end;

opaque symbol mul_com x y : π (mul x y = mul y x) ≔
begin
  induction
  { assume y; rewrite muln0; reflexivity }
  { assume p; induction
    { reflexivity }
    { assume q; simplify; rewrite Pos.mul_com; reflexivity } }
end;

opaque symbol mul_assoc x y z : π (mul (mul x y) z = mul x (mul y z)) ≔
begin
  induction
  { reflexivity }
  { assume p; induction
    { reflexivity }
    { assume q; induction
      { reflexivity }
      { assume r; simplify; rewrite Pos.mul_assoc; reflexivity } } }
end;

opaque symbol mul_distr_l a x y :
  π (mul a (add x y) = add (mul a x) (mul a y)) ≔
begin
  induction
  { reflexivity }
  { assume p; induction
    { reflexivity }
    { assume q; induction
      { reflexivity }
      { assume r; simplify; rewrite Pos.mul_distr_l; reflexivity } } }
end;

opaque symbol mul_distr_r a x y :
  π (mul (add x y) a = add (mul x a) (mul y a)) ≔
begin
  assume a x y; rewrite mul_com; rewrite mul_com x a;
  rewrite mul_com y a; refine mul_distr_l a x y
end;

opaque symbol mul_succ x y : π (mul (succ x) y = add (mul x y) y) ≔
begin
  induction
  { assume y; simplify; rewrite mul1n; reflexivity }
  { assume p; induction
    { reflexivity }
    { assume q; simplify; rewrite Pos.mul_succ; reflexivity } }
end;

// Comparison

symbol compare : N → N → Comp;

rule compare N0        N0        ↪ Eq
with compare N0        (Npos _)  ↪ Lt
with compare (Npos _)  N0        ↪ Gt
with compare (Npos $p) (Npos $q) ↪ Pos.compare $p $q;

opaque symbol compare_com x y : π (compare y x = opp (compare x y)) ≔
begin
  induction
  { induction { reflexivity } { assume q; reflexivity } }
  { assume p; induction
    { reflexivity }
    { assume q; simplify; refine Pos.compare_com p q } }
end;

opaque symbol compare_decides x y : π (compare x y = Eq ⇒ x = y) ≔
begin
  induction
  { induction
    { assume h; reflexivity }
    { assume q h; apply ⊥ₑ; apply Lt≠Eq h } }
  { assume p; induction
    { assume h; apply ⊥ₑ; apply Gt≠Eq h }
    { assume q h; apply feq Npos; apply Pos.compare_decides p q h } }
end;

// shortcuts

symbol _1 ≔ Npos Pos._1;
symbol _2 ≔ Npos Pos._2;
symbol _3 ≔ Npos Pos._3;
symbol _4 ≔ Npos Pos._4;
symbol _5 ≔ Npos Pos._5;
symbol _6 ≔ Npos Pos._6;
symbol _7 ≔ Npos Pos._7;
symbol _8 ≔ Npos Pos._8;
symbol _9 ≔ Npos Pos._9;
symbol _10 ≔ Npos Pos._10;

// enable parsing of natural numbers in decimal notation

builtin "0" ≔ N0;
builtin "1" ≔ _1;
builtin "2" ≔ _2;
builtin "3" ≔ _3;
builtin "4" ≔ _4;
builtin "5" ≔ _5;
builtin "6" ≔ _6;
builtin "7" ≔ _7;
builtin "8" ≔ _8;
builtin "9" ≔ _9;
builtin "10" ≔ _10;

builtin "+" ≔ add;
builtin "*" ≔ mul;

assert ⊢ add 1009 11 ≡ 1020;
assert ⊢ mul 12 0 ≡ 0;
assert ⊢ sub 1020 11 ≡ 1009;
