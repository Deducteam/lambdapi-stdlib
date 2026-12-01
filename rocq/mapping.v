From Stdlib Require Export Classical_Prop ClassicalEpsilon Bool Arith List PArith ZArith.
From Stdlib Require Export FunctionalExtensionality.
From Stdlib Require Import Lia PropExtensionality.
(* Not imported because it would hide functions on lists like length. *)
From Stdlib Require String.
#[warnings="-stdlib-vector"] From Stdlib Require VectorDef.

(* Prop *)

Definition imp (p q : Prop) : Prop := p -> q.

Lemma or_elim (P Q R: Prop): P \/ Q -> (P -> R) -> (Q -> R) -> R.
Proof. intros [h|h] pr qr; auto. Qed.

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

(* Option *)

Definition option' (A : Type') := {| type := option A; el := None |}.
Canonical option'.

(* Coprod *)

Definition sum' (A B : Type') := {| type := sum A B; el := inl (el A) |}.
Canonical sum'.

Definition sum_case {A B C : Type'} (s : sum A B) (f : A -> C) (g : B -> C) :=
  match s with inl x => f x | inr y => g y end.

Definition is_inl {A B : Type'} (s : sum A B) :=
  match s with inl _ => True | inr _ => False end.

(* String *)

Definition string' :=
  {| type := Stdlib.Strings.String.string;
     el := Stdlib.Strings.String.EmptyString |}.
Canonical string'.

(* Univ *)

Inductive level := level_prop | level_set.

Definition univ (l : level) : Type :=
  match l with level_prop => Prop | level_set => Type' end.

Definition univ_el (l : level) : univ l -> Type :=
  match l with level_prop => fun P => P | level_set => fun A => type A end.

(* Tactic *)

Inductive Tactic : Type :=
| tac_admit
| tac_all_hyps (f : forall l (a : univ l), univ_el l a -> Tactic)
| tac_apply l (a : univ l) (x : univ_el l a)
| tac_assume (s : Stdlib.Strings.String.string) l (a : univ l)
    (f : univ_el l a -> Tactic)
| tac_assumption
| tac_change l (a : univ l) (x : univ_el l a)
| tac_compose (t u : Tactic)
| tac_fail
| tac_first_hyp (f : forall l (a : univ l), univ_el l a -> Tactic)
| tac_focus (s : Stdlib.Strings.String.string)
| tac_generalize l (a : univ l) (x : univ_el l a)
| tac_have (s : Stdlib.Strings.String.string) l (a : univ l) (x : univ_el l a)
| tac_induction
| tac_orelse (t u : Tactic)
| tac_print (s : Stdlib.Strings.String.string)
| tac_refine (s : Stdlib.Strings.String.string)
| tac_reflexivity
| tac_remove l (a : univ l) (x : univ_el l a)
| tac_repeat (t : Tactic)
| tac_rewrite (s p : Stdlib.Strings.String.string) l (a : univ l)
    (x : univ_el l a)
| tac_set (s : Stdlib.Strings.String.string) l (a : univ l) (x : univ_el l a)
| tac_simplify
| tac_simplify_beta
| tac_solve
| tac_symmetry
| tac_try (t : Tactic)
| tac_why3.

Definition tac_nothing := tac_try tac_fail.

Fixpoint tac_times n t :=
  match n with
  | 0 => tac_nothing
  | S n => tac_compose t (tac_times n t)
  end.

(* Epsilon *)

Definition eps {A : Type'} (P: type A -> Prop): type A
  := epsilon (inhabits (el A)) P.

Lemma eps_spec {A : Type'} {P : type A -> Prop} : (exists x, P x) -> P (eps P).
Proof. intro h. unfold eps. apply epsilon_spec. exact h. Qed.

(* Subset *)

Definition subset {A : Type'} {P: type A -> Prop} (h: @ex A (fun x : A => P x))
  : Type' := {| type := sig P; el := exist P (eps P) (eps_spec h) |}.
Canonical subset.

(* List *)

Definition list' (A : Type') := {| type := list A; el := nil |}.
Canonical list'.

Section List.

Context {A : Type'}.

Implicit Types (x y : A) (l m : list A) (n : nat) (p : A -> bool).

Definition isnil l := match l with nil => true | _ => false end.

Definition nseq n x := repeat x n.
Definition ncons n x l := repeat x n ++ l.
Definition rcons l x := l ++ x :: nil.
Definition indexes l := seq 0 (length l).
Definition belast x l := removelast (x :: l).

Definition last x l := List.last l x.

(* nth x l n is propositionally but not definitionally equal to
   List.nth n l x: on a variable n, List.nth n nil x does not reduce. *)
Fixpoint nth x l n :=
  match l, n with
  | nil, _ => x
  | y :: _, 0 => y
  | _ :: l, S n => nth x l n
  end.

Definition nths x l := map (nth x l).

Fixpoint set_nth x l n y :=
  match n, l with
  | 0, nil => y :: nil
  | 0, _ :: l => y :: l
  | S n, nil => x :: set_nth x nil n y
  | S n, z :: l => z :: set_nth x l n y
  end.

Fixpoint rem_nth l n :=
  match l, n with
  | nil, _ => nil
  | _ :: l, 0 => l
  | x :: l, S n => x :: rem_nth l n
  end.

Fixpoint find p l :=
  match l with
  | nil => 0
  | x :: l => if p x then 0 else S (find p l)
  end.

(* count p l is propositionally but not definitionally equal to
   length (filter p l). *)
Fixpoint count p l :=
  match l with
  | nil => 0
  | x :: l => if p x then S (count p l) else count p l
  end.

Fixpoint split l : list A * list A :=
  match l with
  | x :: (y :: l) => let r := split l in (x :: fst r, y :: snd r)
  | _ => (l, nil)
  end.

Section beq.

Variable beq : A -> A -> bool.

Fixpoint eql l m :=
  match l, m with
  | nil, nil => true
  | x :: l, y :: m => beq x y && eql l m
  | _, _ => false
  end.

Definition mem x l := existsb (beq x) l.

Definition incl l m := forallb (fun x => mem x m) l.

Fixpoint index x l :=
  match l with
  | nil => 0
  | y :: l => if beq x y then 0 else S (index x l)
  end.

Definition is_constant l :=
  match l with
  | nil => true
  | x :: l => if forallb (beq x) l then true else false
  end.

Fixpoint uniq l :=
  match l with
  | nil => true
  | x :: l => if negb (mem x l) then uniq l else false
  end.

Fixpoint subseq l m :=
  match l, m with
  | nil, nil => true
  | x :: l, y :: m => if beq x y then subseq l m else false
  | _, _ => false
  end.

Fixpoint is_prefix l m :=
  match l, m with
  | nil, _ => true
  | _ :: _, nil => false
  | x :: l, y :: m => if beq x y then is_prefix l m else false
  end.

Definition is_infix l :=
  match l with
  | nil => fun _ => true
  | x :: l =>
    fix aux m :=
      match m with
      | nil => false
      | y :: m => if beq x y then is_prefix l m else aux m
      end
  end.

Definition infix_index l :=
  match l with
  | nil => fun _ => 0
  | x :: l =>
    fix aux m :=
      match m with
      | nil => 0
      | y :: m =>
        if beq x y then if is_prefix l m then 0 else S (length m)
        else S (aux m)
      end
  end.

Fixpoint undup l :=
  match l with
  | nil => nil
  | x :: l => let l' := undup l in if mem x l' then l' else x :: l'
  end.

Fixpoint undup_first l :=
  match l with
  | nil => nil
  | x :: l => x :: filter (fun y => negb (beq x y)) (undup_first l)
  end.

(* merge l nil is propositionally but not definitionally equal to l. *)
Fixpoint merge l :=
  match l with
  | nil => fun m => m
  | x :: l' =>
    fix aux m :=
      match m with
      | nil => l
      | y :: m' => if beq x y then x :: merge l' m else y :: aux m'
      end
  end.

Fixpoint mergesort_aux n l :=
  match n, l with
  | S n, _ :: (_ :: _) =>
    let s := split l in
    merge (mergesort_aux n (fst s)) (mergesort_aux n (snd s))
  | _, _ => l
  end.

Definition mergesort l := mergesort_aux (length l) l.

End beq.

End List.

Fixpoint incr_nth l n :=
  match n, l with
  | 0, nil => 1 :: nil
  | 0, k :: l => S k :: l
  | S n, nil => 0 :: incr_nth nil n
  | S n, k :: l => k :: incr_nth l n
  end.

Fixpoint Arr n (A B : Type') : Type :=
  match n with 0 => B | S n => A -> Arr n A B end.

Fixpoint seqn_acc {A : Type'} n (l : list A) : Arr n A (list A) :=
  match n with
  | 0 => rev_append l nil
  | S n => fun x => seqn_acc n (x :: l)
  end.

Definition unzip1 {A B : Type'} (l : list (A * B)) : list A := map fst l.
Definition unzip2 {A B : Type'} (l : list (A * B)) : list B := map snd l.

Fixpoint all2 {A B : Type'} (p : A -> B -> bool) l m :=
  match l, m with
  | nil, nil => true
  | x :: l, y :: m => p x y && all2 p l m
  | _, _ => false
  end.

Definition foldl {A B : Type'} (f : A -> B -> A) x l := fold_left f l x.

(* mergesort (x :: y :: l) is propositionally but not definitionally equal to
   merge (mergesort (x :: fst (split l))) (mergesort (y :: snd (split l))).
   So, we need to prove here the lemmas that rely on this equality. *)

Lemma length_merge {A : Type'} (beq : A -> A -> bool) (l m : list A) :
  length (merge beq l m) = length l + length m.
Proof.
  revert m. induction l as [|x l IHl]; intro m. reflexivity.
  induction m as [|y m IHm]; simpl. rewrite Nat.add_0_r. reflexivity.
  destruct (beq x y); simpl.
  rewrite IHl. reflexivity.
  simpl in IHm. rewrite IHm, Nat.add_succ_r. reflexivity.
Qed.

Lemma count_merge {A : Type'} (p : A -> bool) (beq : A -> A -> bool)
  (l m : list A) : count p (merge beq l m) = count p l + count p m.
Proof.
  revert m. induction l as [|x l IHl]; intro m. reflexivity.
  induction m as [|y m IHm]; simpl. rewrite Nat.add_0_r. reflexivity.
  destruct (beq x y); simpl.
  rewrite IHl. simpl. destruct (p x); reflexivity.
  simpl in IHm. rewrite IHm. destruct (p x); destruct (p y); lia.
Qed.

Lemma list_ind2 {A : Type} (P : list A -> Prop) (P0 : P nil)
  (P1 : forall x, P (x :: nil)) (P2 : forall x y l, P l -> P (x :: y :: l)) :
  forall l, P l.
Proof.
  fix IH 1. intros [|x [|y l]]. exact P0. apply P1. apply P2. apply IH.
Qed.

Lemma length_split {A : Type'} (l : list A) :
  length (fst (split l)) + length (snd (split l)) = length l.
Proof.
  induction l as [|x|x y l IH] using list_ind2; simpl; lia.
Qed.

Lemma count_split {A : Type'} (p : A -> bool) (l : list A) :
  count p (fst (split l)) + count p (snd (split l)) = count p l.
Proof.
  induction l as [|x|x y l IH] using list_ind2; simpl.
  reflexivity.
  destruct (p x); reflexivity.
  destruct (p x); destruct (p y); lia.
Qed.

Lemma size_mergesort {A : Type'} (beq : A -> A -> bool) (l : list A) :
  length (mergesort beq l) = length l.
Proof.
  unfold mergesort. generalize (length l) at 1. intro n. revert l.
  induction n as [|n IHn]; intros [|x [|y l]]; try reflexivity.
  cbn [mergesort_aux]. cbv zeta.
  rewrite length_merge, !IHn. apply length_split.
Qed.

Lemma count_mergesort {A : Type'} (p : A -> bool) (beq : A -> A -> bool)
  (l : list A) : count p (mergesort beq l) = count p l.
Proof.
  unfold mergesort. generalize (length l). intro n. revert l.
  induction n as [|n IHn]; intros [|x [|y l]]; try reflexivity.
  cbn [mergesort_aux]. cbv zeta.
  rewrite count_merge, !IHn. apply count_split.
Qed.

(* Impred *)

Definition Prop' := {| type := Prop; el := True |}.
Canonical Prop'.

(* PropExt *)

Lemma propExt (p q : Prop) : (p -> q) -> (q -> p) -> p = q.
Proof.
  intros pq qp. apply propositional_extensionality. split; assumption.
Qed.

(* Conj *)

Fixpoint conj_list (l : list Prop) : Prop :=
  match l with
  | nil => True
  | p :: nil => p
  | p :: l => p /\ conj_list l
  end.

(* Disj *)

Fixpoint disj_list (l : list Prop) : Prop :=
  match l with
  | nil => False
  | p :: nil => p
  | p :: l => p \/ disj_list l
  end.

Definition preserves_contents (f : list nat) (l : list Prop) : bool :=
  incl Nat.eqb (indexes l) f.

(* NaryFun *)

Definition VSet := Stdlib.Vectors.VectorDef.t Type'.
Definition vnil : VSet 0 := Stdlib.Vectors.VectorDef.nil Type'.
Definition vcons (t : Type') n (ts : VSet n) : VSet (S n) :=
  Stdlib.Vectors.VectorDef.cons Type' t n ts.
Definition VSet_ind := @Stdlib.Vectors.VectorDef.t_ind Type'.
Definition vtl n (ts : VSet (S n)) : VSet n := Stdlib.Vectors.VectorDef.tl ts.
Definition vcst n (t : Type') : VSet n := Stdlib.Vectors.VectorDef.const t n.

Fixpoint nfun n (ts : VSet n) (b : Type') : Type' :=
  match ts with
  | Stdlib.Vectors.VectorDef.nil _ => b
  | Stdlib.Vectors.VectorDef.cons _ t n ts => arrow t (nfun n ts b)
  end.

Definition Endo n (a : Type') : Type := nfun n (vcst n a) a.

Fixpoint nlift (a b : Type') n (ts : VSet n) (op : a -> b)
  : nfun n ts a -> nfun n ts b :=
  match ts with
  | Stdlib.Vectors.VectorDef.nil _ => fun f => op f
  | Stdlib.Vectors.VectorDef.cons _ t n ts =>
    fun f x => nlift a b n ts op (f x)
  end.

Fixpoint nlift2 (a b c : Type') n (ts : VSet n) (op : a -> b -> c)
  : nfun n ts a -> nfun n ts b -> nfun n ts c :=
  match ts with
  | Stdlib.Vectors.VectorDef.nil _ => fun f g => op f g
  | Stdlib.Vectors.VectorDef.cons _ t n ts =>
    fun f g x => nlift2 a b c n ts op (f x) (g x)
  end.

Fixpoint ncong n (ts : VSet n) (r : Type')
  : nfun n ts r -> nfun n ts r -> Prop :=
  match ts with
  | Stdlib.Vectors.VectorDef.nil _ => fun f g => f = g
  | Stdlib.Vectors.VectorDef.cons _ t n ts =>
    fun f g => forall x y, x = y -> ncong n ts r (f x) (g y)
  end.

Fixpoint nsubst n (ts : VSet n)
  : nfun n ts Prop' -> nfun n ts Prop' -> Prop :=
  match ts with
  | Stdlib.Vectors.VectorDef.nil _ => fun f g => f -> g
  | Stdlib.Vectors.VectorDef.cons _ t n ts =>
    fun f g => forall x y, x = y -> nsubst n ts (f x) (g y)
  end.

Fixpoint nquant (q : forall a : Type', (a -> Prop) -> Prop) n (ts : VSet n)
  : nfun n ts Prop' -> Prop :=
  match ts with
  | Stdlib.Vectors.VectorDef.nil _ => fun p => p
  | Stdlib.Vectors.VectorDef.cons _ t n ts =>
    fun p => q t (fun x => nquant q n ts (p x))
  end.

Definition nall n := nquant (fun a => @all a) n.
Definition nex n := nquant (fun a => @ex a) n.

(* DepProd *)

Definition sigT' (A : Type') (P : A -> Type') :=
  {| type := sigT P; el := existT P (el A) (el (P (el A))) |}.
Canonical sigT'.

Definition transport {A : Type'} (P : A -> Type') {x y : A} (h : x = y)
  : P x -> P y :=
  match h in _ = z return P x -> P z with eq_refl => fun u => u end.

Lemma eq_dpair {A : Type'} {P : A -> Type'} (x y : A) (u : P x) (v : P y)
  (h : x = y) : transport P h u = v -> existT P x u = existT P y v.
Proof. destruct h. intro e. rewrite <- e. reflexivity. Qed.
