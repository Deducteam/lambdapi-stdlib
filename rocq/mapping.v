From Stdlib Require Export Classical_Prop ClassicalEpsilon Bool Arith List PArith ZArith.

(* Prop *)

Definition imp (p q : Prop) : Prop := p -> q.

(* Set *)

Record Type' := { type :> Type; el : type }.

(* FOL *)

Definition all {a : Type'} (P: a -> Prop) : Prop := forall x:a, P x.

Lemma ex_elim {A: Type'} {P: A -> Prop} (h: @ex A (fun x : A => P x)) (Q: Prop)
  (i: forall x:A, (P x) -> Q): Q.
Proof. destruct h. exact (i x H). Qed.

(* HOL *)

Definition arrowd (A: Type') (B: A -> Type'): Type'
 := {| type := forall x:A, B x; el := fun x:A => el (B x) |}.
Canonical arrowd.

Definition arrow (A B: Type'): Type' := arrowd A (fun _ => B).

(* Eq *)

Lemma ind_eq : forall {a : Type'} {x y : a}, (x = y) -> forall p, (p y) -> p x.
Proof. intros a x y e p py. rewrite e. exact py. Qed.

Definition neq {a : Type'} (x y : a) := ~ (x = y).

(* Bool *)

Definition bool' := {| type := bool ; el := true|}.
Canonical bool'.

Definition if' (b : bool) {a : Type'} (e1 : a) (e2 : a) := if b then e1 else e2.

(* Comp *)

Definition comparison' := {| type := comparison ; el := Eq|}.
Canonical comparison'.

Definition isEq (c : comparison) := match c with Eq => true | _ => false end.
Definition isLt (c : comparison) := match c with Lt => true | _ => false end.
Definition isGt (c : comparison) := match c with Gt => true | _ => false end.
Definition isLe (c : comparison) := match c with Gt => false | _ => true end.
Definition isGe (c : comparison) := match c with Lt => false | _ => true end.

Definition case_Comp (A : Type') (c : comparison') (x y z : A) :=
  match c with Eq => x | Lt => y | Gt => z end.

(* Nat *)

Definition nat' := {| type := nat; el := 0 |}.
Canonical nat'.

Definition is0 n := match n with 0 => true | _ => false end.

Definition geb n m := leb m n.
Definition gtb n m := leb (S m) n.

(* Pos *)

Definition positive' := {| type := positive; el := xH |}.
Canonical positive'.

Definition isI p := match p with xI _ => true | _ => false end.
Definition isO p := match p with xO _ => true | _ => false end.
Definition isH p := match p with xH => true | _ => false end.

Definition projO p := match p with xO q => q | _ => p end.
Definition projI p := match p with xI q => q | _ => p end.

(* val is propositionally but not definitionally equal to Pos.to_nat:

Definition iter_op {A} (op:A->A->A) :=
  fix iter (p:positive) (a:A) : A :=
  match p with
    | 1 => a
    | p~0 => iter p (op a a)
    | p~1 => op a (iter p (op a a))
  end.

Definition to_nat (x:positive) : nat := iter_op plus x (S O). *)

Fixpoint val p :=
  match p with
  | xH => 1
  | xO q => 2 * val q
  | xI q => S (2 * val q)
  end.

Definition compare_acc p c q := Pos.compare_cont c p q.

(* Z *)

Definition Z' := {| type := Z; el := Z0 |}.
Canonical Z'.

Definition isZ0 x := match x with Z0 => true | _ => false end.
Definition isZpos x := match x with Zpos _ => true | _ => false end.
Definition isZneg x := match x with Zneg _ => true | _ => false end.

Definition sign x := match x with Zneg _ => Zneg xH | _ => Zpos xH end.

Fixpoint power_pos x p :=
  match p with
  | xH => x
  | xO q => let y := power_pos x q in Z.mul y y
  | xI q => let y := power_pos x q in Z.mul x (Z.mul y y)
  end.

Definition power x y :=
  match y with Z0 => Zpos xH | Zpos p => power_pos x p | Zneg _ => Z0 end.

(* Prod *)

Definition prod' (A B : Type')
  := {| type := prod A B; el := pair (el A) (el B) |}.
Canonical prod'.

(* Epsilon *)

Definition eps {A : Type'} (P: type A -> Prop): type A
  := epsilon (inhabits (el A)) P.

Lemma eps_spec {A : Type'} {P : type A -> Prop} : (exists x, P x) -> P (eps P).
Proof. intro h. unfold eps. apply epsilon_spec. exact h. Qed.

(* Subset *)

Definition subset {A : Type'} {P: type A -> Prop} (h: @ex A (fun x : A => P x))
  : Type' := {| type := sig P; el := exist P (eps P) (eps_spec h) |}.
Canonical subset.
