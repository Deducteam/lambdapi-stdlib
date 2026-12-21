// Prop
builtin "Prop" ≔ Props.Prop;
builtin "True" ≔ Props.{|⊤|};
builtin "I" ≔ Props.{|⊤ᵢ|};
builtin "False" ≔ Props.{|⊥|};
builtin "False_ind" ≔ Props.{|⊥ₑ|};
builtin "imp" ≔ Props.{|⇒|};
builtin "not" ≔ Props.{|¬|};
builtin "and" ≔ Props.{|∧|};
builtin "@conj" ≔ Props.{|∧ᵢ|};
builtin "@proj1" ≔ Props.{|∧ₑ₁|};
builtin "@proj2" ≔ Props.{|∧ₑ₂|};
builtin "or" ≔ Props.{|∨|};
builtin "@or_introl" ≔ Props.{|∨ᵢ₁|};
builtin "@or_intror" ≔ Props.{|∨ᵢ₂|};
builtin "or_elim" ≔ Props.{|∨ₑ|};
builtin "@ex_intro" ≔ Props.{|∃ᵢ|};
builtin "@ex_elim" ≔ Props.{|∃ₑ|};
builtin "iff" ≔ Props.{|⇔|};

// Set
builtin "Type'" ≔ Sets.Set;
builtin "nat" ≔ Sets.{|ι|};
builtin "el" ≔ Sets.el;

// Poly
builtin "Type" ≔ Poly.Scheme;
builtin "type" ≔ Poly.{|↑|};
builtin "poly" ≔ Poly.{|∀ₛ|};
builtin "forall_set" ≔ Poly.{|∀ₚ|};

// PolyEpsilon
builtin "poly_eps" ≔ PolyEpsilon.{|εₚ|};
builtin "poly_eps_spec" ≔ PolyEpsilon.{|εₚᵢ|};

// Prod
builtin "prod" ≔ Prod.Prod;
builtin "prod" ≔ Prod.{|×|};
builtin "@pair" ≔ Prod.{|‚|};
builtin "@prod_ind" ≔ Prod.ind_Prod;
builtin "@fst" ≔ Prod.{|₁|};
builtin "@snd" ≔ Prod.{|₂|};

// Option
builtin "option" ≔ Option.option;
builtin "@None" ≔ Option.none;
builtin "@Some" ≔ Option.some;

// Coprod
builtin "sum" ≔ Coprod.Sum;
builtin "sum" ≔ Coprod.sum;
builtin "@inl" ≔ Coprod.inl;
builtin "@inr" ≔ Coprod.inr;
builtin "@sum_ind" ≔ Coprod.ind_Sum;
builtin "@sum_case" ≔ Coprod.sum_case;
builtin "@is_inl" ≔ Coprod.is_inl;

// String
builtin "Stdlib.Strings.String.string" ≔ String.String;
builtin "Stdlib.Strings.String.string" ≔ String.string;

// Univ
builtin "level" ≔ Univ.L;
builtin "level_prop" ≔ Univ.prop;
builtin "level_set" ≔ Univ.set_;
builtin "univ" ≔ Univ.U;
builtin "univ_el" ≔ Univ.{|η|};

// Tactic
builtin "Tactic" ≔ Tactic.Tactic;
builtin "tac_admit" ≔ Tactic.{|#admit|};
builtin "tac_all_hyps" ≔ Tactic.{|#all_hyps|};
builtin "tac_apply" ≔ Tactic.{|#apply|};
builtin "tac_assume" ≔ Tactic.{|#assume|};
builtin "tac_assumption" ≔ Tactic.{|#assumption|};
builtin "tac_change" ≔ Tactic.{|#change|};
builtin "tac_fail" ≔ Tactic.{|#fail|};
builtin "tac_first_hyp" ≔ Tactic.{|#first_hyp|};
builtin "tac_focus" ≔ Tactic.{|#focus|};
builtin "tac_generalize" ≔ Tactic.{|#generalize|};
builtin "tac_have" ≔ Tactic.{|#have|};
builtin "tac_induction" ≔ Tactic.{|#induction|};
builtin "tac_orelse" ≔ Tactic.{|#orelse|};
builtin "tac_print" ≔ Tactic.{|#print|};
builtin "tac_refine" ≔ Tactic.{|#refine|};
builtin "tac_reflexivity" ≔ Tactic.{|#reflexivity|};
builtin "tac_remove" ≔ Tactic.{|#remove|};
builtin "tac_repeat" ≔ Tactic.{|#repeat|};
builtin "tac_rewrite" ≔ Tactic.{|#rewrite|};
builtin "tac_set" ≔ Tactic.{|#set|};
builtin "tac_simplify" ≔ Tactic.{|#simplify|};
builtin "tac_simplify_beta" ≔ Tactic.{|#simplify_beta|};
builtin "tac_solve" ≔ Tactic.{|#solve|};
builtin "tac_symmetry" ≔ Tactic.{|#symmetry|};
builtin "tac_try" ≔ Tactic.{|#try|};
builtin "tac_why3" ≔ Tactic.{|#why3|};
builtin "tac_compose" ≔ Tactic.{|&|};
builtin "tac_nothing" ≔ Tactic.nothing;
builtin "tac_times" ≔ Tactic.times;

// FOL
builtin "@all" ≔ FOL.{|∀|};
builtin "@ex" ≔ FOL.{|∃|};
builtin "@ex_intro" ≔ FOL.{|∃ᵢ|};
builtin "@ex_elim" ≔ FOL.{|∃ₑ|};

// HOL
builtin "arrow" ≔ HOL.{|⤳|};
builtin "arrowd" ≔ HOL.{|⤳d|};

// Eq
builtin "@eq" ≔ Eq.{|=|};
builtin "@eq_refl" ≔ Eq.eq_refl;
builtin "@ind_eq" ≔ Eq.ind_eq;
builtin "@neq" ≔ Eq.{|≠|};

// Bool
builtin "bool" ≔ Bool.{|𝔹|};
builtin "bool" ≔ Bool.bool;
builtin "true" ≔ Bool.true;
builtin "false" ≔ Bool.false;
builtin "bool_ind" ≔ Bool.{|ind_𝔹|};
builtin "Is_true" ≔ Bool.istrue;
builtin "negb" ≔ Bool.not;
builtin "orb" ≔ Bool.or;
builtin "andb" ≔ Bool.and;
builtin "@if'" ≔ Bool.if;
builtin "xorb" ≔ Bool.xorb;

// Classic
builtin "@classic" ≔ Classic.em; 

// Comp
builtin "comparison" ≔ Comp.Comp;
builtin "Lt" ≔ Comp.Lt;
builtin "Gt" ≔ Comp.Gt;
builtin "Eq" ≔ Comp.Eq;
builtin "comparison_ind" ≔ Comp.ind_Comp;
builtin "comparison" ≔ Comp.comp;
builtin "isEq" ≔ Comp.isEq;
builtin "isLt" ≔ Comp.isLt;
builtin "isGt" ≔ Comp.isGt;
builtin "isLe" ≔ Comp.isLe;
builtin "isGe" ≔ Comp.isGe;
builtin "CompOpp" ≔ Comp.opp;
builtin "case_Comp" ≔ Comp.case_Comp;

// Epsilon
builtin "@eps" ≔ Epsilon.{|ε|};
builtin "@eps_spec" ≔ Epsilon.{|εᵢ|};

// Nat
builtin "nat" ≔ Nat.{|ℕ|};
builtin "O" ≔ Nat._0;
builtin "S" ≔ Nat.{|+1|};
builtin "nat_ind" ≔ Nat.{|ind_ℕ|};
builtin "nat" ≔ Nat.nat;
builtin "is0" ≔ Nat.is0;
builtin "Nat.add" ≔ Nat.{|+|};
builtin "Nat.sub" ≔ Nat.{|-|};
builtin "Nat.pred" ≔ Nat.{|∸1|};
builtin "Nat.mul" ≔ Nat.{|*|};
builtin "Nat.leb" ≔ Nat.{|≤|};
builtin "Nat.ltb" ≔ Nat.{|<|};
builtin "Nat.eqb" ≔ Nat.eqn;
builtin "Nat.even" ≔ Nat.even;
builtin "Nat.max" ≔ Nat.max;
builtin "Nat.min" ≔ Nat.min;
builtin "Nat.pow" ≔ Nat.{|^|};
builtin "Stdlib.Arith.Factorial.fact" ≔ Nat.!;
builtin "Nat.div2" ≔ Nat.div2;
builtin "Nat.odd" ≔ Nat.odd;
builtin "Nat.double" ≔ Nat.double;
builtin "Nat.shiftl" ≔ Nat.{|<<<|};
builtin "Nat.shiftr" ≔ Nat.{|>>>|};
builtin "Nat.bitwise" ≔ Nat.bitwise;
builtin "Nat.land" ≔ Nat.{|&&|};
builtin "Nat.lor" ≔ Nat.{|⎪⎪|};
builtin "Nat.ldiff" ≔ Nat.diff;
builtin "Nat.lxor" ≔ Nat.xor;
builtin "Nat.testbit" ≔ Nat.testbit;

// List
builtin "list" ≔ List.{|𝕃|};
builtin "list" ≔ List.list;
builtin "@nil" ≔ List.{|□|};
builtin "@cons" ≔ List.{|⸬|};
builtin "@list_ind" ≔ List.{|ind_𝕃|};
builtin "@isnil" ≔ List.{|is□|};
builtin "@hd" ≔ List.head;
builtin "@tl" ≔ List.behead;
builtin "@eql" ≔ List.eql;
builtin "@length" ≔ List.size;
builtin "@app" ≔ List.{|++|};
builtin "@nseq" ≔ List.nseq;
builtin "@ncons" ≔ List.ncons;
builtin "@rev_append" ≔ List.catrev;
builtin "@rcons" ≔ List.rcons;
builtin "Arr" ≔ List.Arr;
builtin "@seqn_acc" ≔ List.seqn_acc;
builtin "seq" ≔ List.iota;
builtin "@indexes" ≔ List.indexes;
builtin "@last" ≔ List.last;
builtin "@belast" ≔ List.belast;
builtin "@nth" ≔ List.nth;
builtin "@set_nth" ≔ List.set_nth;
builtin "incr_nth" ≔ List.incr_nth;
builtin "@combine" ≔ List.zip;
builtin "@unzip1" ≔ List.unzip1;
builtin "@unzip2" ≔ List.unzip2;
builtin "@all2" ≔ List.all2;
builtin "@skipn" ≔ List.drop;
builtin "@firstn" ≔ List.take;
builtin "@mem" ≔ List.{|∈|};
builtin "@index" ≔ List.index;
builtin "@existsb" ≔ List.has;
builtin "@forallb" ≔ List.all;
builtin "@find" ≔ List.find;
builtin "@count" ≔ List.count;
builtin "@is_constant" ≔ List.is_constant;
builtin "@uniq" ≔ List.uniq;
builtin "@subseq" ≔ List.subseq;
builtin "@incl" ≔ List.{|⊆|};
builtin "@is_prefix" ≔ List.is_prefix;
builtin "@is_infix" ≔ List.is_infix;
builtin "@infix_index" ≔ List.infix_index;
builtin "@filter" ≔ List.filter;
builtin "@rem_nth" ≔ List.rem_nth;
builtin "@undup" ≔ List.undup;
builtin "@undup_first" ≔ List.undup_first;
builtin "@map" ≔ List.map;
builtin "@nths" ≔ List.nths;
builtin "@fold_right" ≔ List.foldr;
builtin "@foldl" ≔ List.foldl;
builtin "@split" ≔ List.split;
builtin "@merge" ≔ List.merge;
builtin "@mergesort" ≔ List.mergesort;
builtin "@size_mergesort" ≔ List.size_mergesort;
builtin "@count_mergesort" ≔ List.count_mergesort;

// Pos
builtin "positive" ≔ Pos.{|ℙ|};
builtin "xI" ≔ Pos.I;
builtin "xO" ≔ Pos.O;
builtin "xH" ≔ Pos.H;
builtin "positive_ind" ≔ Pos.{|ind_ℙ|};
builtin "positive" ≔ Pos.pos;
builtin "isI" ≔ Pos.isI;
builtin "isO" ≔ Pos.isO;
builtin "isH" ≔ Pos.isH;
builtin "projO" ≔ Pos.projO;
builtin "projI" ≔ Pos.projI;
builtin "Pos.succ" ≔ Pos.succ;
builtin "val" ≔ Pos.nat;
builtin "Pos.add" ≔ Pos.add;
builtin "Pos.add_carry" ≔ Pos.add_carry;
builtin "Pos.pred_double" ≔ Pos.pos_pred_double;
builtin "compare_acc" ≔ Pos.compare_acc;
builtin "Pos.compare" ≔ Pos.compare;
builtin "Pos.mul" ≔ Pos.mul;

// N
builtin "N" ≔ N.N;
builtin "N0" ≔ N.N0;
builtin "Npos" ≔ N.Npos;
builtin "N_ind" ≔ N.ind_N;
builtin "N" ≔ N.{|𝕟2|};
builtin "isN0" ≔ N.isN0;
builtin "isNpos" ≔ N.isNpos;
builtin "projNpos" ≔ N.projNpos;
builtin "N.succ" ≔ N.succ;
builtin "Pos.pred_N" ≔ N.pos_pred_N;
builtin "N.pred" ≔ N.pred;
builtin "N.double" ≔ N.double;
builtin "N.succ_double" ≔ N.succ_double;
builtin "pred_double" ≔ N.pred_double;
builtin "N.div2" ≔ N.div2;
builtin "N_val" ≔ N.nat;
builtin "N_of_nat" ≔ N.of_nat;
builtin "N.add" ≔ N.add;
builtin "Pos.mask" ≔ N.mask;
builtin "Pos.IsNul" ≔ N.IsNul;
builtin "Pos.IsPos" ≔ N.IsPos;
builtin "Pos.IsNeg" ≔ N.IsNeg;
builtin "Pos.mask_ind" ≔ N.ind_mask;
builtin "Pos.mask" ≔ N.msk;
builtin "Pos.double_mask" ≔ N.double_mask;
builtin "Pos.succ_double_mask" ≔ N.succ_double_mask;
builtin "Pos.double_pred_mask" ≔ N.double_pred_mask;
builtin "Pos.sub_mask" ≔ N.sub_mask;
builtin "Pos.sub_mask_carry" ≔ N.sub_mask_carry;
builtin "mask_to_N" ≔ N.mask_to_N;
builtin "N.sub" ≔ N.sub;
builtin "N.mul" ≔ N.mul;
builtin "N.compare" ≔ N.compare;

// Z
builtin "Z" ≔ Z.{|ℤ|};
builtin "Z0" ≔ Z.Z0;
builtin "Zpos" ≔ Z.Zpos;
builtin "Zneg" ≔ Z.Zneg;
builtin "Z_ind" ≔ Z.{|ind_ℤ|};
builtin "Z" ≔ Z.int;
builtin "isZ0" ≔ Z.isZ0;
builtin "isZpos" ≔ Z.isZpos;
builtin "isZneg" ≔ Z.isZneg;
builtin "sign" ≔ Z.sign;
builtin "Z.opp" ≔ Z.{|—|};
builtin "Z.double" ≔ Z.double;
builtin "Z.succ_double" ≔ Z.succ_double;
builtin "Z.pred_double" ≔ Z.pred_double;
builtin "Z.pos_sub" ≔ Z.sub;
builtin "Z.add" ≔ Z.{|+|};
builtin "Z.sub" ≔ Z.{|-|};
builtin "Z.mul" ≔ Z.{|*|};
builtin "power_pos" ≔ Z.power_pos;
builtin "power" ≔ Z.{|^|};
builtin "Z.compare" ≔ Z.{|≐|};
builtin "Z.sgn" ≔ Z.sgn;

// Quotient
builtin "Quot" ≔ Quotient.Quot;
builtin "Quot" ≔ Quotient.{|⫽|};
builtin "Quot_cl" ≔ Quotient.cl;
builtin "Quot_ind" ≔ Quotient.ind_Quot;
builtin "Quot_sound" ≔ Quotient.sound;
builtin "Quot_lift" ≔ Quotient.lift;
builtin "Quot_lift2" ≔ Quotient.lift2;

// QuotientExample
builtin "int_add_com" ≔ QuotientExample.{|+_com|};

// DepProd
builtin "@sigT" ≔ DepProd.DProd;
builtin "@sigT" ≔ DepProd.dprod;
builtin "@existT" ≔ DepProd.dpair;
builtin "@sigT_ind" ≔ DepProd.ind_DProd;
builtin "@projT1" ≔ DepProd.{|proj₁|};
builtin "@projT2" ≔ DepProd.{|proj₂|};
builtin "@transport" ≔ DepProd.transport;
builtin "@eq_dpair" ≔ DepProd.eq_dpair;

// Subset
builtin "@sig" ≔ Subset.Subset;
builtin "@exist" ≔ Subset.mk;
builtin "@sig_ind" ≔ Subset.ind_Subset;
builtin "@subset" ≔ Subset.subset;
builtin "@proj1_sig" ≔ Subset.elt;
builtin "@proj2_sig" ≔ Subset.prf;

// Impred
builtin "Prop" ≔ Impred.o;

// PropExt
builtin "propExt" ≔ PropExt.propExt;

// FunExt
builtin "@functional_extensionality" ≔ FunExt.funExt;

// Conj
builtin "conj_list" ≔ Conj.conj;

// Disj
builtin "disj_list" ≔ Disj.disj;

// NaryFun
builtin "VSet" ≔ NaryFun.VSet;
builtin "vnil" ≔ NaryFun.{|◃|};
builtin "vcons" ≔ NaryFun.{|▹|};
builtin "VSet_ind" ≔ NaryFun.ind_VSet;
builtin "vtl" ≔ NaryFun.tl;
builtin "vcst" ≔ NaryFun.vcst;
builtin "nfun" ≔ NaryFun.fun;
builtin "Endo" ≔ NaryFun.Endo;
builtin "nlift" ≔ NaryFun.lift;
builtin "nlift2" ≔ NaryFun.lift2;
builtin "ncong" ≔ NaryFun.cong;
builtin "nsubst" ≔ NaryFun.subst;
builtin "nquant" ≔ NaryFun.{|quantₙ|};
builtin "nall" ≔ NaryFun.{|∀ₙ|};
builtin "nex" ≔ NaryFun.{|∃ₙ|};

// BHK
builtin "Prop" ≔ BHK.Prop;
builtin "BHK_True" ≔ BHK.{|⊤|};
builtin "BHK_False" ≔ BHK.{|⊥|};
builtin "imp" ≔ BHK.{|⇒|};
builtin "BHK_and" ≔ BHK.{|∧|};
builtin "BHK_or" ≔ BHK.{|∨|};
builtin "@all" ≔ BHK.{|∀|};
builtin "BHK_ex" ≔ BHK.{|∃|};
