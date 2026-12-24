/-
Lean definitions used by mapping.lp to translate Lambdapi symbols. Each
definition below has the same computational behavior as the Lambdapi symbol
mapped to it (see the rewrite rules in the corresponding Lambdapi file).
-/

namespace LP

/- ------------------------------------------------------------------------ -/
/-! Set -/

/-- Lambdapi's Set is mapped to NonemptyType. A nonempty type is used as a
type through NonemptyType.type, and a Lean type having a Nonempty instance
is used as a NonemptyType through the coercion below. -/

instance : CoeSort NonemptyType Type := ⟨NonemptyType.type⟩

instance (a : NonemptyType) : Nonempty a := a.property

instance (a : Type) [h : Nonempty a] : CoeDep Type a NonemptyType :=
  ⟨⟨a, h⟩⟩

noncomputable def el (a : NonemptyType) : a := Classical.choice a.property

/- ------------------------------------------------------------------------ -/
/-! Prop -/

abbrev imp (p q : Prop) : Prop := p → q

/- Versions with explicit arguments of Lean functions having implicit
arguments (mapping a Lambdapi symbol to @f would prevent Lean from
inserting implicit lambdas). -/

theorem false_elim (p : Prop) (h : False) : p := h.elim

theorem and_intro (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem and_left (p q : Prop) (h : p ∧ q) : p := h.1

theorem and_right (p q : Prop) (h : p ∧ q) : q := h.2

theorem or_inl (p q : Prop) (h : p) : p ∨ q := .inl h

theorem or_inr (p q : Prop) (h : q) : p ∨ q := .inr h

theorem or_elim (p q r : Prop) (h : p ∨ q) (f : p → r) (g : q → r) : r :=
  h.elim f g

/- ------------------------------------------------------------------------ -/
/-! FOL -/

abbrev all (a : NonemptyType) (p : a → Prop) : Prop := ∀ x, p x

abbrev ex (a : NonemptyType) (p : a → Prop) : Prop := Exists p

theorem ex_intro (a : NonemptyType) (p : a → Prop) (x : a) (h : p x) :
    ex a p := ⟨x, h⟩

theorem ex_elim (a : NonemptyType) (p : a → Prop) (h : ex a p)
    (q : Prop) (f : ∀ x, p x → q) : q := Exists.elim h f

/- ------------------------------------------------------------------------ -/
/-! HOL -/

abbrev arrow (a b : NonemptyType) : NonemptyType := ⟨a → b, inferInstance⟩

abbrev arrowd (a : NonemptyType) (b : a → NonemptyType) : NonemptyType :=
  ⟨(x : a) → b x, inferInstance⟩

/- ------------------------------------------------------------------------ -/
/-! Eq -/

theorem eq_refl (a : NonemptyType) (x : a) : x = x := rfl

abbrev eq (a : NonemptyType) (x y : a) : Prop := x = y

theorem feq (a b : NonemptyType) (f : a → b) (x y : a) (h : x = y) :
    f x = f y :=
  congrArg f h

theorem ind_eq (a : NonemptyType) (x y : a) (h : x = y) (p : a → Prop)
    (hy : p y) : p x := h ▸ hy

theorem ind_eq_dep (a : NonemptyType) (x : a) (p : ∀ y, x = y → Prop)
    (hx : p x (eq_refl a x)) (y : a) (h : x = y) : p y h := by
  subst h; exact hx

/- ------------------------------------------------------------------------ -/
/-! Poly -/

abbrev Scheme := Type 1
abbrev Els (s : Scheme) : Type 1 := s
abbrev mono (a : NonemptyType) : Scheme := ULift.{1,0} a
abbrev poly (s : NonemptyType → Scheme) : Scheme := ∀ a : NonemptyType, s a
abbrev forall_set (p : NonemptyType → Prop) : Prop := ∀ a : NonemptyType, p a

/- ------------------------------------------------------------------------ -/
/-! PolyEpsilon -/

noncomputable def poly_eps (p : NonemptyType → Prop) : NonemptyType :=
  Classical.epsilon p

theorem poly_eps_spec (p : NonemptyType → Prop)
    (h : ¬ forall_set (fun a => ¬ p a)) : p (poly_eps p) := by
  have hw : ∃ a : NonemptyType, p a := by
    apply Classical.byContradiction
    intro hn
    apply h
    intro a hp
    exact hn ⟨a, hp⟩
  exact Classical.epsilon_spec hw

/- ------------------------------------------------------------------------ -/
/-! Bool -/

theorem ind_Bool (p : Bool → Prop) (ht : p true) (hf : p false) :
    ∀ b, p b
  | true => ht
  | false => hf

def istrue : Bool → Prop
  | true => True
  | false => False

def xorb : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

def bool_if : Bool → (a : NonemptyType) → a → a → a
  | true, _, x, _ => x
  | false, _, _, y => y

/- ------------------------------------------------------------------------ -/
/-! Comp -/

theorem ind_Comp (p : Ordering → Prop) (he : p .eq) (hl : p .lt)
    (hg : p .gt) : ∀ c, p c
  | .eq => he
  | .lt => hl
  | .gt => hg

def isEq : Ordering → Bool
  | .eq => true
  | .lt => false
  | .gt => false

def isLt : Ordering → Bool
  | .eq => false
  | .lt => true
  | .gt => false

def isGt : Ordering → Bool
  | .eq => false
  | .lt => false
  | .gt => true

def isLe : Ordering → Bool
  | .eq => true
  | .lt => true
  | .gt => false

def isGe : Ordering → Bool
  | .eq => true
  | .lt => false
  | .gt => true

def opp : Ordering → Ordering
  | .eq => .eq
  | .lt => .gt
  | .gt => .lt

def case_Comp (a : NonemptyType) : Ordering → a → a → a → a
  | .eq, x, _, _ => x
  | .lt, _, x, _ => x
  | .gt, _, _, x => x

/- ------------------------------------------------------------------------ -/
/-! Nat -/

theorem ind_Nat (p : Nat → Prop) (h0 : p .zero)
    (hs : ∀ n, p n → p (.succ n)) : ∀ n, p n
  | .zero => h0
  | .succ n => hs n (ind_Nat p h0 hs n)

def is0 : Nat → Bool
  | .zero => true
  | .succ _ => false

def pred : Nat → Nat
  | .zero => .zero
  | .succ x => x

def eqn : Nat → Nat → Bool
  | .zero, .zero => true
  | .succ x, .succ y => eqn x y
  | .zero, .succ _ => false
  | .succ _, .zero => false

def add : Nat → Nat → Nat
  | .zero, y => y
  | .succ x, y => .succ (add x y)

def even : Nat → Bool
  | .zero => true
  | .succ .zero => false
  | .succ (.succ x) => even x

def sub : Nat → Nat → Nat
  | .zero, _ => .zero
  | .succ x, .zero => .succ x
  | .succ x, .succ y => sub x y

def mul : Nat → Nat → Nat
  | .zero, _ => .zero
  | .succ x, y => add y (mul x y)

def le : Nat → Nat → Bool
  | .zero, _ => true
  | .succ _, .zero => false
  | .succ x, .succ y => le x y

def max : Nat → Nat → Nat
  | .zero, x => x
  | .succ x, .zero => .succ x
  | .succ x, .succ y => .succ (max x y)

def min : Nat → Nat → Nat
  | .zero, _ => .zero
  | .succ _, .zero => .zero
  | .succ x, .succ y => .succ (min x y)

def pow : Nat → Nat → Nat
  | _, .zero => .succ .zero
  | n, .succ m => mul n (pow n m)

def fact : Nat → Nat
  | .zero => .succ .zero
  | .succ n => mul (.succ n) (fact n)

def div2 : Nat → Nat
  | .zero => .zero
  | .succ .zero => .zero
  | .succ (.succ x) => .succ (div2 x)

def shiftl : Nat → Nat → Nat
  | x, .zero => x
  | x, .succ n => add (shiftl x n) (shiftl x n)

def shiftr : Nat → Nat → Nat
  | x, .zero => x
  | x, .succ n => div2 (shiftr x n)

def bitwise : (Bool → Bool → Bool) → Nat → Nat → Nat → Nat
  | _, .zero, _, _ => .zero
  | op, .succ n, a, b =>
    add (bool_if (op (!(even a)) (!(even b))) Nat (.succ .zero) .zero)
      (mul (.succ (.succ .zero)) (bitwise op n (div2 a) (div2 b)))

def testbit : Nat → Nat → Bool
  | a, .zero => !(even a)
  | a, .succ n => testbit (div2 a) n

/- ------------------------------------------------------------------------ -/
/-! Pos -/

inductive Pos : Type
  | I : Pos → Pos
  | O : Pos → Pos
  | H : Pos

instance : Nonempty Pos := ⟨.H⟩

theorem ind_Pos (p : Pos → Prop) (hI : ∀ x, p x → p (.I x))
    (hO : ∀ x, p x → p (.O x)) (hH : p .H) : ∀ x, p x
  | .I x => hI x (ind_Pos p hI hO hH x)
  | .O x => hO x (ind_Pos p hI hO hH x)
  | .H => hH

def isI : Pos → Bool
  | .I _ => true
  | .O _ => false
  | .H => false

def isO : Pos → Bool
  | .I _ => false
  | .O _ => true
  | .H => false

def isH : Pos → Bool
  | .I _ => false
  | .O _ => false
  | .H => true

def projO : Pos → Pos
  | .O x => x
  | .I x => .I x
  | .H => .H

def projI : Pos → Pos
  | .I x => x
  | .O x => .O x
  | .H => .H

def succ : Pos → Pos
  | .I x => .O (succ x)
  | .O x => .I x
  | .H => .O .H

def val : Pos → Nat
  | .H => .succ .zero
  | .O x => mul (.succ (.succ .zero)) (val x)
  | .I x => .succ (mul (.succ (.succ .zero)) (val x))

mutual

def padd : Pos → Pos → Pos
  | .I x, .I q => .O (add_carry x q)
  | .I x, .O q => .I (padd x q)
  | .O x, .I q => .I (padd x q)
  | .O x, .O q => .O (padd x q)
  | .I x, .H => .O (succ x)
  | .O x, .H => .I x
  | .H, .I q => .O (succ q)
  | .H, .O q => .I q
  | .H, .H => .O .H

def add_carry : Pos → Pos → Pos
  | .I x, .I q => .I (add_carry x q)
  | .I x, .O q => .O (add_carry x q)
  | .O x, .I q => .O (add_carry x q)
  | .O x, .O q => .I (padd x q)
  | .I x, .H => .I (succ x)
  | .O x, .H => .O (succ x)
  | .H, .I q => .I (succ q)
  | .H, .O q => .O (succ q)
  | .H, .H => .I .H

end

def pos_pred_double : Pos → Pos
  | .I x => .I (.O x)
  | .O x => .I (pos_pred_double x)
  | .H => .H

def compare_acc : Pos → Ordering → Pos → Ordering
  | .I x, c, .I q => compare_acc x c q
  | .I x, _, .O q => compare_acc x .gt q
  | .I _, _, .H => .gt
  | .O x, _, .I q => compare_acc x .lt q
  | .O x, c, .O q => compare_acc x c q
  | .O _, _, .H => .gt
  | .H, _, .I _ => .lt
  | .H, _, .O _ => .lt
  | .H, c, .H => c

def pmul : Pos → Pos → Pos
  | .I x, y => padd y (.O (pmul x y))
  | .O x, y => .O (pmul x y)
  | .H, y => y

/- ------------------------------------------------------------------------ -/
/-! Z -/

inductive Z : Type
  | Z0 : Z
  | Zpos : Pos → Z
  | Zneg : Pos → Z

instance : Nonempty Z := ⟨.Z0⟩

theorem ind_Z (p : Z → Prop) (h0 : p .Z0) (hp : ∀ x, p (.Zpos x))
    (hn : ∀ x, p (.Zneg x)) : ∀ x, p x
  | .Z0 => h0
  | .Zpos x => hp x
  | .Zneg x => hn x

def isZ0 : Z → Bool
  | .Z0 => true
  | .Zpos _ => false
  | .Zneg _ => false

def isZpos : Z → Bool
  | .Z0 => false
  | .Zpos _ => true
  | .Zneg _ => false

def isZneg : Z → Bool
  | .Z0 => false
  | .Zpos _ => false
  | .Zneg _ => true

def sgn : Z → Z
  | .Z0 => .Z0
  | .Zpos _ => .Zpos .H
  | .Zneg _ => .Zneg .H

def zopp : Z → Z
  | .Z0 => .Z0
  | .Zpos p => .Zneg p
  | .Zneg p => .Zpos p

def double : Z → Z
  | .Z0 => .Z0
  | .Zpos p => .Zpos (.O p)
  | .Zneg p => .Zneg (.O p)

def succ_double : Z → Z
  | .Z0 => .Zpos .H
  | .Zpos p => .Zpos (.I p)
  | .Zneg p => .Zneg (pos_pred_double p)

def pred_double : Z → Z
  | .Z0 => .Zneg .H
  | .Zpos p => .Zpos (pos_pred_double p)
  | .Zneg p => .Zneg (.I p)

def pos_sub : Pos → Pos → Z
  | .I p, .I q => double (pos_sub p q)
  | .I p, .O q => succ_double (pos_sub p q)
  | .I p, .H => .Zpos (.O p)
  | .O p, .I q => pred_double (pos_sub p q)
  | .O p, .O q => double (pos_sub p q)
  | .O p, .H => .Zpos (pos_pred_double p)
  | .H, .I q => .Zneg (.O q)
  | .H, .O q => .Zneg (pos_pred_double q)
  | .H, .H => .Z0

def zadd : Z → Z → Z
  | .Z0, y => y
  | .Zpos x, .Z0 => .Zpos x
  | .Zneg x, .Z0 => .Zneg x
  | .Zpos x, .Zpos y => .Zpos (padd x y)
  | .Zpos x, .Zneg y => pos_sub x y
  | .Zneg x, .Zpos y => pos_sub y x
  | .Zneg x, .Zneg y => .Zneg (padd x y)

def zmul : Z → Z → Z
  | .Z0, _ => .Z0
  | _, .Z0 => .Z0
  | .Zpos x, .Zpos y => .Zpos (pmul x y)
  | .Zpos x, .Zneg y => .Zneg (pmul x y)
  | .Zneg x, .Zpos y => .Zneg (pmul x y)
  | .Zneg x, .Zneg y => .Zpos (pmul x y)

def power_pos (x : Z) : Pos → Z
  | .H => x
  | .O p => let r := power_pos x p; zmul r r
  | .I p => let r := power_pos x p; zmul x (zmul r r)

def zpow : Z → Z → Z
  | _, .Z0 => .Zpos .H
  | x, .Zpos p => power_pos x p
  | _, .Zneg _ => .Z0

def zcmp : Z → Z → Ordering
  | .Z0, .Z0 => .eq
  | .Z0, .Zpos _ => .lt
  | .Z0, .Zneg _ => .gt
  | .Zpos _, .Z0 => .gt
  | .Zpos p, .Zpos q => compare_acc p .eq q
  | .Zpos _, .Zneg _ => .gt
  | .Zneg _, .Z0 => .lt
  | .Zneg _, .Zpos _ => .lt
  | .Zneg p, .Zneg q => opp (compare_acc p .eq q)

/- ------------------------------------------------------------------------ -/
/-! N -/

inductive N : Type
  | N0 : N
  | Npos : Pos → N

instance : Nonempty N := ⟨.N0⟩

theorem ind_N (p : N → Prop) (h0 : p .N0) (hp : ∀ x, p (.Npos x)) :
    ∀ x, p x
  | .N0 => h0
  | .Npos x => hp x

def isN0 : N → Bool
  | .N0 => true
  | .Npos _ => false

def isNpos : N → Bool
  | .N0 => false
  | .Npos _ => true

def projNpos : N → Pos
  | .Npos p => p
  | .N0 => .H

def nsucc : N → N
  | .N0 => .Npos .H
  | .Npos p => .Npos (succ p)

def pos_pred_N : Pos → N
  | .H => .N0
  | .O p => .Npos (pos_pred_double p)
  | .I p => .Npos (.O p)

def npred : N → N
  | .N0 => .N0
  | .Npos p => pos_pred_N p

def ndouble : N → N
  | .N0 => .N0
  | .Npos p => .Npos (.O p)

def nsucc_double : N → N
  | .N0 => .Npos .H
  | .Npos p => .Npos (.I p)

def npred_double : N → N
  | .N0 => .N0
  | .Npos p => .Npos (pos_pred_double p)

def ndiv2 : N → N
  | .N0 => .N0
  | .Npos .H => .N0
  | .Npos (.O p) => .Npos p
  | .Npos (.I p) => .Npos p

def nval : N → Nat
  | .N0 => .zero
  | .Npos p => val p

def of_nat : Nat → N
  | .zero => .N0
  | .succ n => nsucc (of_nat n)

def nadd : N → N → N
  | .N0, y => y
  | .Npos p, .N0 => .Npos p
  | .Npos p, .Npos q => .Npos (padd p q)

inductive mask : Type
  | IsNul : mask
  | IsPos : Pos → mask
  | IsNeg : mask

instance : Nonempty mask := ⟨.IsNul⟩

theorem ind_mask (p : mask → Prop) (h0 : p .IsNul)
    (hp : ∀ x, p (.IsPos x)) (hn : p .IsNeg) : ∀ x, p x
  | .IsNul => h0
  | .IsPos x => hp x
  | .IsNeg => hn

def double_mask : mask → mask
  | .IsNul => .IsNul
  | .IsPos p => .IsPos (.O p)
  | .IsNeg => .IsNeg

def succ_double_mask : mask → mask
  | .IsNul => .IsPos .H
  | .IsPos p => .IsPos (.I p)
  | .IsNeg => .IsNeg

def double_pred_mask : Pos → mask
  | .I p => .IsPos (.O (.O p))
  | .O p => .IsPos (.O (pos_pred_double p))
  | .H => .IsNul

mutual

def sub_mask : Pos → Pos → mask
  | .I p, .I q => double_mask (sub_mask p q)
  | .I p, .O q => succ_double_mask (sub_mask p q)
  | .I p, .H => .IsPos (.O p)
  | .O p, .I q => succ_double_mask (sub_mask_carry p q)
  | .O p, .O q => double_mask (sub_mask p q)
  | .O p, .H => .IsPos (pos_pred_double p)
  | .H, .H => .IsNul
  | .H, .I _ => .IsNeg
  | .H, .O _ => .IsNeg

def sub_mask_carry : Pos → Pos → mask
  | .I p, .I q => succ_double_mask (sub_mask_carry p q)
  | .I p, .O q => double_mask (sub_mask p q)
  | .I p, .H => .IsPos (pos_pred_double p)
  | .O p, .I q => double_mask (sub_mask_carry p q)
  | .O p, .O q => succ_double_mask (sub_mask_carry p q)
  | .O p, .H => double_pred_mask p
  | .H, _ => .IsNeg

end

def mask_to_N : mask → N
  | .IsNul => .N0
  | .IsPos p => .Npos p
  | .IsNeg => .N0

def nsub : N → N → N
  | .N0, _ => .N0
  | .Npos p, .N0 => .Npos p
  | .Npos p, .Npos q => mask_to_N (sub_mask p q)

def nmul : N → N → N
  | .N0, _ => .N0
  | .Npos _, .N0 => .N0
  | .Npos p, .Npos q => .Npos (pmul p q)

def ncmp : N → N → Ordering
  | .N0, .N0 => .eq
  | .N0, .Npos _ => .lt
  | .Npos _, .N0 => .gt
  | .Npos p, .Npos q => compare_acc p .eq q

/- ------------------------------------------------------------------------ -/
/-! Option -/

abbrev none (a : NonemptyType) : Option a := .none

abbrev some (a : NonemptyType) (x : a) : Option a := .some x

/- ------------------------------------------------------------------------ -/
/-! Prod -/

abbrev pair (a b : NonemptyType) (x : a) (y : b) : a × b := (x, y)

theorem ind_Prod (a b : NonemptyType) (p : a × b → Prop)
    (f : ∀ x y, p (pair a b x y)) : ∀ z, p z
  | (x, y) => f x y

abbrev fst (a b : NonemptyType) (z : a × b) : a := z.1

abbrev snd (a b : NonemptyType) (z : a × b) : b := z.2

/- ------------------------------------------------------------------------ -/
/-! Coprod -/

abbrev inl (a b : NonemptyType) (x : a) : Sum a b := .inl x

abbrev inr (a b : NonemptyType) (y : b) : Sum a b := .inr y

theorem ind_Sum (a b : NonemptyType) (p : Sum a b → Prop)
    (f : ∀ x, p (inl a b x))
    (g : ∀ y, p (inr a b y)) : ∀ z, p z
  | .inl x => f x
  | .inr y => g y

def sum_case (a b c : NonemptyType) :
    Sum a b → (a → c) → (b → c) → c
  | .inl x, f, _ => f x
  | .inr y, _, g => g y

def is_inl (a b : NonemptyType) : Sum a b → Prop
  | .inl _ => True
  | .inr _ => False

/- ------------------------------------------------------------------------ -/
/-! Transport -/

def transport (a : NonemptyType) (p : a → NonemptyType) (x y : a)
    (h : x = y) (u : p x) : p y :=
  @Eq.rec a x (fun y _ => p y) u y h

/- ------------------------------------------------------------------------ -/
/-! DepProd -/

def DProd (a : NonemptyType) (p : a → NonemptyType) : Type :=
  Sigma fun x => p x

instance (a : NonemptyType) (p : a → NonemptyType) : Nonempty (DProd a p) :=
  let x := Classical.choice a.property
  ⟨⟨x, Classical.choice (p x).property⟩⟩

abbrev dpair (a : NonemptyType) (p : a → NonemptyType) (x : a) (u : p x) :
    DProd a p :=
  ⟨x, u⟩

theorem ind_DProd (a : NonemptyType) (p : a → NonemptyType)
    (q : DProd a p → Prop) (f : ∀ x u, q (dpair a p x u)) : ∀ z, q z
  | ⟨x, u⟩ => f x u

abbrev proj1 (a : NonemptyType) (p : a → NonemptyType) (z : DProd a p) : a :=
  z.1

abbrev proj2 (a : NonemptyType) (p : a → NonemptyType) (z : DProd a p) :
    p (proj1 a p z) :=
  z.2

/- ------------------------------------------------------------------------ -/
/-! Subset -/

abbrev Subset (a : NonemptyType) (p : a → Prop) : Type := Subtype p

abbrev mk (a : NonemptyType) (p : a → Prop) (x : a) (h : p x) : Subset a p :=
  ⟨x, h⟩

theorem ind_Subset (a : NonemptyType) (p : a → Prop) (q : Subset a p → Prop)
    (f : ∀ x h, q (mk a p x h)) : ∀ z, q z
  | ⟨x, h⟩ => f x h

abbrev elt (a : NonemptyType) (p : a → Prop) (z : Subset a p) : a := z.1

theorem prf (a : NonemptyType) (p : a → Prop) (z : Subset a p) :
    p (elt a p z) :=
  z.2

def subset (a : NonemptyType) (p : a → Prop) (_ : ex a p) : Type :=
  Subtype p

instance (a : NonemptyType) (p : a → Prop) (h : ex a p) :
    Nonempty (subset a p h) :=
  let ⟨x, hx⟩ := h; ⟨⟨x, hx⟩⟩

/- ------------------------------------------------------------------------ -/
/-! Quotient -/

def Quot (a : NonemptyType) (r : a → a → Prop) : Type := _root_.Quot r

instance (a : NonemptyType) (r : a → a → Prop) : Nonempty (Quot a r) :=
  ⟨_root_.Quot.mk r (Classical.choice a.property)⟩

abbrev cl (a : NonemptyType) (r : a → a → Prop) (x : a) : Quot a r :=
  _root_.Quot.mk r x

theorem ind_Quot (a : NonemptyType) (r : a → a → Prop) (p : Quot a r → Prop)
    (f : ∀ x, p (cl a r x)) : ∀ q, p q :=
  _root_.Quot.ind f

theorem sound (a : NonemptyType) (r : a → a → Prop) (x y : a) (h : r x y) :
    cl a r x = cl a r y :=
  _root_.Quot.sound h

abbrev lift (a : NonemptyType) (r : a → a → Prop) (b : NonemptyType)
    (f : a → b) (h : ∀ x y, r x y → f x = f y) (q : Quot a r) : b :=
  _root_.Quot.lift f h q

/- ------------------------------------------------------------------------ -/
/-! Epsilon -/

noncomputable def eps (a : NonemptyType) (p : a → Prop) : a :=
  Classical.epsilon p

theorem eps_spec (a : NonemptyType) (p : a → Prop) (h : ex a p) :
    p (eps a p) :=
  Classical.epsilon_spec h

/- ------------------------------------------------------------------------ -/
/-! PropExt -/

theorem propExt (p q : Prop) (h1 : p → q) (h2 : q → p) : p = q :=
  propext ⟨h1, h2⟩

/- ------------------------------------------------------------------------ -/
/-! FunExt -/

theorem funExt (a b : NonemptyType) (f g : a → b)
    (h : ∀ x, f x = g x) : f = g :=
  funext h

/- ------------------------------------------------------------------------ -/
/-! Univ -/

inductive L : Type
  | prop : L
  | set : L

def U : L → Type 1
  | .prop => ULift Prop
  | .set => NonemptyType

def η : (l : L) → U l → Type
  | .prop => fun p => PLift p.down
  | .set => fun a => a.type

/- ------------------------------------------------------------------------ -/
/-! Tactic -/

inductive Tactic : Type 1
  | tac_admit : Tactic
  | tac_all_hyps : ((l : L) → (a : U l) → η l a → Tactic) → Tactic
  | tac_apply : (l : L) → (a : U l) → η l a → Tactic
  | tac_assume : String → (l : L) → (a : U l) → (η l a → Tactic) → Tactic
  | tac_assumption : Tactic
  | tac_change : (l : L) → U l → Tactic
  | seq : Tactic → Tactic → Tactic
  | tac_fail : Tactic
  | tac_first_hyp : ((l : L) → (a : U l) → η l a → Tactic) → Tactic
  | tac_focus : String → Tactic
  | tac_generalize : (l : L) → (a : U l) → η l a → Tactic
  | tac_have : String → (l : L) → (a : U l) → η l a → Tactic
  | tac_induction : Tactic
  | tac_orelse : Tactic → Tactic → Tactic
  | tac_print : String → Tactic
  | tac_refine : String → Tactic
  | tac_reflexivity : Tactic
  | tac_remove : (l : L) → (a : U l) → η l a → Tactic
  | tac_repeat : Tactic → Tactic
  | tac_rewrite : String → String → (l : L) → (a : U l) → η l a → Tactic
  | tac_set : String → (l : L) → (a : U l) → η l a → Tactic
  | tac_simplify : Tactic
  | tac_simplify_beta : Tactic
  | tac_solve : Tactic
  | tac_symmetry : Tactic
  | tac_try : Tactic → Tactic
  | tac_why3 : Tactic
  | tac_with_goal : (l : L) → (U l → Tactic) → Tactic

def times : Nat → Tactic → Tactic
  | .zero, _ => .tac_try .tac_fail
  | .succ n, t => .seq t (times n t)

/- ------------------------------------------------------------------------ -/
/-! List -/

abbrev nil (a : NonemptyType) : List a := []

abbrev cons (a : NonemptyType) (x : a) (l : List a) : List a := x :: l

theorem ind_List (a : NonemptyType) (p : List a → Prop) (h0 : p (nil a))
    (hs : ∀ x l, p l → p (cons a x l)) : ∀ l, p l
  | [] => h0
  | x :: l => hs x l (ind_List a p h0 hs l)

section List

variable (a : NonemptyType)

def is_nil : List a → Bool
  | [] => true
  | _ :: _ => false

def head (x : a) : List a → a
  | [] => x
  | y :: _ => y

def behead : List a → List a
  | [] => []
  | _ :: l => l

def eql (beq : a → a → Bool) : List a → List a → Bool
  | [], [] => true
  | _ :: _, [] => false
  | [], _ :: _ => false
  | x :: l, y :: m => (beq x y).and (eql beq l m)

def size : List a → Nat
  | [] => .zero
  | _ :: l => .succ (size l)

def cat : List a → List a → List a
  | [], m => m
  | x :: l, m => x :: cat l m

def nseq : Nat → a → List a
  | .zero, _ => []
  | .succ n, x => x :: nseq n x

def ncons : Nat → a → List a → List a
  | .zero, _, l => l
  | .succ n, x, l => x :: ncons n x l

def catrev : List a → List a → List a
  | [], l => l
  | x :: l, m => catrev l (x :: m)

def rcons : List a → a → List a
  | [], x => [x]
  | e :: l, x => e :: rcons l x

def last : a → List a → a
  | x, [] => x
  | _, [e] => e
  | x, _ :: e :: l => last x (e :: l)

def belast : a → List a → List a
  | _, [] => []
  | x, e :: l => x :: belast e l

def nth : a → List a → Nat → a
  | x, [], _ => x
  | _, e :: _, .zero => e
  | x, _ :: l, .succ n => nth x l n

def set_nth : a → List a → Nat → a → List a
  | _, [], .zero, y => [y]
  | _, _ :: l, .zero, y => y :: l
  | x, [], .succ i, y => x :: set_nth x [] i y
  | x, e :: l, .succ i, y => e :: set_nth x l i y

def mem (beq : a → a → Bool) (x : a) : List a → Bool
  | [] => false
  | y :: l => (beq x y).or (mem beq x l)

def index (beq : a → a → Bool) (x : a) : List a → Nat
  | [] => .zero
  | y :: l => bool_if (beq x y) Nat .zero (.succ (index beq x l))

def has (p : a → Bool) : List a → Bool
  | [] => false
  | x :: l => bool_if (p x) Bool true (has p l)

def lall (p : a → Bool) : List a → Bool
  | [] => true
  | x :: l => bool_if (p x) Bool (lall p l) false

def find (p : a → Bool) : List a → Nat
  | [] => .zero
  | x :: l => bool_if (p x) Nat .zero (.succ (find p l))

def count (p : a → Bool) : List a → Nat
  | [] => .zero
  | x :: l => bool_if (p x) Nat (.succ (count p l)) (count p l)

def is_constant (beq : a → a → Bool) : List a → Bool
  | [] => true
  | x :: l => bool_if (lall a (beq x) l) Bool true false

def uniq (beq : a → a → Bool) : List a → Bool
  | [] => true
  | x :: l => bool_if (!(mem a beq x l)) Bool (uniq beq l) false

def subseq (beq : a → a → Bool) : List a → List a → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: l1, y :: l2 => bool_if (beq x y) Bool (subseq beq l1 l2) false

def incl (beq : a → a → Bool) : List a → List a → Bool
  | k0 :: k, l => (mem a beq k0 l).and (incl beq k l)
  | [], _ => true

def is_prefix (beq : a → a → Bool) : List a → List a → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: l1, y :: l2 => bool_if (beq x y) Bool (is_prefix beq l1 l2) false

def is_infix (beq : a → a → Bool) : List a → List a → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: l1, y :: l2 =>
    bool_if (beq x y) Bool (is_prefix a beq l1 l2) (is_infix beq (x :: l1) l2)

def infix_index (beq : a → a → Bool) : List a → List a → Nat
  | [], _ => .zero
  | _ :: _, [] => .zero
  | x :: l1, y :: l2 =>
    bool_if (beq x y) Nat
      (bool_if (is_prefix a beq l1 l2) Nat .zero (.succ (size a l2)))
      (.succ (infix_index beq (x :: l1) l2))

def filter (p : a → Bool) : List a → List a
  | [] => []
  | x :: l => bool_if (p x) (List a) (x :: filter p l) (filter p l)

def rem_nth : List a → Nat → List a
  | [], _ => []
  | _ :: l, .zero => l
  | l0 :: l, .succ n => l0 :: rem_nth l n

def undup (beq : a → a → Bool) : List a → List a
  | [] => []
  | x :: l =>
    let l' := undup beq l; bool_if (mem a beq x l') (List a) l' (x :: l')

def undup_first (beq : a → a → Bool) : List a → List a
  | [] => []
  | x :: l => x :: filter a (fun y => !(beq x y)) (undup_first beq l)

def split : List a → List a × List a
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: l => let res := split l; (x :: res.1, y :: res.2)

/-- [merge_aux le x l rec m] is [merge le (x :: l) m] when [rec] is
    [merge le l]. -/
def merge_aux (le : a → a → Bool) (x : a) (l : List a)
    (rec : List a → List a) : List a → List a
  | [] => x :: l
  | y :: m =>
    bool_if (le x y) (List a) (x :: rec (y :: m))
      (y :: merge_aux le x l rec m)

def merge (le : a → a → Bool) : List a → List a → List a
  | [], m => m
  | x :: l, m => merge_aux a le x l (merge le l) m

def mergesort_aux (le : a → a → Bool) : Nat → List a → List a
  | .succ n, x :: y :: l =>
    let s := split a (x :: y :: l)
    merge a le (mergesort_aux le n s.1) (mergesort_aux le n s.2)
  | _, l => l

/-- Lambdapi's mergesort uses non-structural recursion. We use a fuel instead,
    so that mergesort (x :: y :: l) is propositionally but not definitionally
    equal to the merge of the mergesorts of the two halves of the split of
    x :: y :: l. Hence, we prove here the lemmas that rely on this
    equality. -/
def mergesort (le : a → a → Bool) (l : List a) : List a :=
  mergesort_aux a le (size a l) l

theorem size_merge (le : a → a → Bool) :
    ∀ l m, size a (merge a le l m) = size a l + size a m := by
  intro l
  induction l with
  | nil => intro m; simp [merge, size]
  | cons x l ih =>
    intro m
    induction m with
    | nil => simp [merge, merge_aux, size]
    | cons y m ihm =>
      simp only [merge] at ihm ⊢
      simp only [merge_aux]
      cases le x y <;> simp [bool_if, size, ih, ihm] <;> omega

theorem count_merge (p : a → Bool) (le : a → a → Bool) :
    ∀ l m, count a p (merge a le l m) = count a p l + count a p m := by
  intro l
  induction l with
  | nil => intro m; simp [merge, count]
  | cons x l ih =>
    intro m
    induction m with
    | nil => simp [merge, merge_aux, count]
    | cons y m ihm =>
      simp only [merge] at ihm ⊢
      simp only [merge_aux]
      cases hxy : le x y <;> cases hx : p x <;> cases hy : p y <;>
        simp [bool_if, count, ih, ihm, hx, hy] at ihm ⊢ <;> omega

theorem size_split :
    ∀ l, size a (split a l).1 + size a (split a l).2 = size a l
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by
    have ih := size_split l
    simp only [split, size]
    omega

theorem count_split (p : a → Bool) :
    ∀ l, count a p (split a l).1 + count a p (split a l).2 = count a p l
  | [] => rfl
  | [x] => by cases hx : p x <;> simp [split, count, bool_if, hx]
  | x :: y :: l => by
    have ih := count_split p l
    simp only [split, count]
    cases hx : p x <;> cases hy : p y <;> simp [bool_if] <;> omega

theorem size_mergesort_aux (le : a → a → Bool) :
    ∀ n l, size a (mergesort_aux a le n l) = size a l
  | .zero, _ => rfl
  | .succ _, [] => rfl
  | .succ _, [_] => rfl
  | .succ n, x :: y :: l => by
    show size a (merge a le (mergesort_aux a le n (split a (x :: y :: l)).1)
      (mergesort_aux a le n (split a (x :: y :: l)).2)) = _
    rw [size_merge, size_mergesort_aux le n, size_mergesort_aux le n,
      size_split]

theorem count_mergesort_aux (p : a → Bool) (le : a → a → Bool) :
    ∀ n l, count a p (mergesort_aux a le n l) = count a p l
  | .zero, _ => rfl
  | .succ _, [] => rfl
  | .succ _, [_] => rfl
  | .succ n, x :: y :: l => by
    show count a p
      (merge a le (mergesort_aux a le n (split a (x :: y :: l)).1)
        (mergesort_aux a le n (split a (x :: y :: l)).2)) = _
    rw [count_merge, count_mergesort_aux p le n, count_mergesort_aux p le n,
      count_split]

theorem size_mergesort (le : a → a → Bool) (l : List a) :
    size a (mergesort a le l) = size a l :=
  size_mergesort_aux a le _ l

theorem count_mergesort (p : a → Bool) (le : a → a → Bool) (l : List a) :
    count a p (mergesort a le l) = count a p l :=
  count_mergesort_aux a p le _ l

end List

def Arr : Nat → NonemptyType → NonemptyType → Type
  | .zero, _, b => b
  | .succ n, a, b => a → Arr n a b

def seqn_acc (a : NonemptyType) : (n : Nat) → List a → Arr n a (List a)
  | .zero, l => catrev a l []
  | .succ n, l => fun x => seqn_acc a n (x :: l)

def iota : Nat → Nat → List Nat
  | _, .zero => []
  | n, .succ k => n :: iota (.succ n) k

def indexes (a : NonemptyType) (l : List a) : List Nat :=
  iota .zero (size a l)

def incr_nth : List Nat → Nat → List Nat
  | [], .zero => [.succ .zero]
  | [], .succ i => .zero :: incr_nth [] i
  | n :: l, .zero => .succ n :: l
  | n :: l, .succ i => n :: incr_nth l i

def zip (a b : NonemptyType) :
    List a → List b → List (a × b)
  | [], _ => []
  | _ :: _, [] => []
  | x :: l, y :: m => (x, y) :: zip a b l m

def unzip1 (a b : NonemptyType) : List (a × b) → List a
  | [] => []
  | (x, _) :: l => x :: unzip1 a b l

def unzip2 (a b : NonemptyType) : List (a × b) → List b
  | [] => []
  | (_, y) :: l => y :: unzip2 a b l

def all2 (a b : NonemptyType) (p : a → b → Bool) :
    List a → List b → Bool
  | [], [] => true
  | x :: l, y :: m => (p x y).and (all2 a b p l m)
  | _, _ => false

def drop (a : NonemptyType) : Nat → List a → List a
  | .zero, l => l
  | .succ _, [] => []
  | .succ n, _ :: l => drop a n l

def take (a : NonemptyType) : Nat → List a → List a
  | .zero, _ => []
  | .succ _, [] => []
  | .succ n, x :: l => x :: take a n l

def map (a b : NonemptyType) (f : a → b) :
    List a → List b
  | [] => []
  | x :: l => f x :: map a b f l

def nths (a : NonemptyType) (x : a) (l : List a) (ns : List Nat) :
    List a :=
  map Nat a (nth a x l) ns

def foldr (a b : NonemptyType) (op : b → a → a) (acc : a) :
    List b → a
  | [] => acc
  | h :: t => op h (foldr a b op acc t)

def foldl (a b : NonemptyType) (op : a → b → a) :
    a → List b → a
  | acc, [] => acc
  | acc, h :: t => foldl a b op (op acc h) t

/- ------------------------------------------------------------------------ -/
/-! Conj -/

def conj : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: c :: l => p ∧ conj (c :: l)

/- ------------------------------------------------------------------------ -/
/-! Disj -/

def disj : List Prop → Prop
  | [] => False
  | [p] => p
  | p :: c :: l => p ∨ disj (c :: l)

/- ------------------------------------------------------------------------ -/
/-! NaryFun -/

inductive VSet : Nat → Type 1
  | vnil : VSet .zero
  | vcons : (t : NonemptyType) → (n : Nat) → VSet n → VSet (.succ n)

theorem ind_VSet (p : (n : Nat) → VSet n → Prop) (h0 : p .zero .vnil)
    (hs : ∀ (t : NonemptyType) (n : Nat) (ts : VSet n), p n ts →
      p (.succ n) (.vcons t n ts)) :
    ∀ (n : Nat) (ts : VSet n), p n ts
  | _, .vnil => h0
  | _, .vcons t n ts => hs t n ts (ind_VSet p h0 hs n ts)

def vtl : (n : Nat) → VSet (.succ n) → VSet n
  | _, .vcons _ _ ts => ts

def vcst : (n : Nat) → (t : NonemptyType) → VSet n
  | .zero, _ => .vnil
  | .succ n, t => .vcons t n (vcst n t)

def nfun : (n : Nat) → VSet n → NonemptyType → NonemptyType
  | _, .vnil, b => b
  | _, .vcons t n ts, b => arrow t (nfun n ts b)

abbrev Endo (n : Nat) (a : NonemptyType) : Type := nfun n (vcst n a) a

def nlift (a b : NonemptyType) :
    (n : Nat) → (ts : VSet n) → (a → b) → nfun n ts a → nfun n ts b
  | _, .vnil, op, f => op f
  | _, .vcons _ n ts, op, f => fun x => nlift a b n ts op (f x)

def nlift2 (a b c : NonemptyType) :
    (n : Nat) → (ts : VSet n) → (a → b → c) →
      nfun n ts a → nfun n ts b → nfun n ts c
  | _, .vnil, op, f, g => op f g
  | _, .vcons _ n ts, op, f, g =>
    fun x => nlift2 a b c n ts op (f x) (g x)

def ncong : (n : Nat) → (ts : VSet n) → (r : NonemptyType) →
    nfun n ts r → nfun n ts r → Prop
  | _, .vnil, _, f, g => f = g
  | _, .vcons t n ts, r, f, g =>
    all t (fun x => all t (fun y => imp (x = y) (ncong n ts r (f x) (g y))))

def nsubst : (n : Nat) → (ts : VSet n) →
    nfun n ts Prop → nfun n ts Prop → Prop
  | _, .vnil, f, g => imp f g
  | _, .vcons t n ts, f, g =>
    all t (fun x => all t (fun y => imp (x = y) (nsubst n ts (f x) (g y))))

def nquant (q : (a : NonemptyType) → (a → Prop) → Prop) :
    (n : Nat) → (ts : VSet n) → nfun n ts Prop → Prop
  | _, .vnil, p => p
  | _, .vcons t n ts, p => q t (fun x => nquant q n ts (p x))

/- ------------------------------------------------------------------------ -/
/-! BHK -/

def BHK_True := ∀ r:Prop, r -> r
def BHK_False := ∀ r:Prop, r
def BHK_and (p q:Prop) := ∀ r:Prop, (p -> q -> r) -> r
def BHK_or (p q:Prop) := ∀ r:Prop, (p -> r) -> (q -> r) -> r
def BHK_ex (a:NonemptyType) (p:a -> Prop) := ∀ r:Prop, (∀ x, p x -> r) -> r

end LP
