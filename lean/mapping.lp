// Mapping of Lambdapi symbols to Lean symbols defined in the Lean
// standard library or in Lambdapi/mapping.lean (namespace LP).

// Set
builtin "NonemptyType" ≔ Set.Set;
builtin "_root_.Nat" ≔ Set.{|ι|};
builtin "LP.el" ≔ Set.el;

// Prop
builtin "Prop" ≔ Prop.Prop;
builtin "True" ≔ Prop.{|⊤|};
builtin "False" ≔ Prop.{|⊥|};
builtin "_root_.True.intro" ≔ Prop.{|⊤ᵢ|};
builtin "LP.false_elim" ≔ Prop.{|⊥ₑ|};
builtin "LP.imp" ≔ Prop.{|⇒|};
builtin "Not" ≔ Prop.{|¬|};
builtin "And" ≔ Prop.{|∧|};
builtin "LP.and_intro" ≔ Prop.{|∧ᵢ|};
builtin "LP.and_left" ≔ Prop.{|∧ₑ₁|};
builtin "LP.and_right" ≔ Prop.{|∧ₑ₂|};
builtin "Or" ≔ Prop.{|∨|};
builtin "LP.or_inl" ≔ Prop.{|∨ᵢ₁|};
builtin "LP.or_inr" ≔ Prop.{|∨ᵢ₂|};
builtin "LP.or_elim" ≔ Prop.{|∨ₑ|};

// FOL
builtin "LP.all" ≔ FOL.{|∀|};
builtin "LP.ex" ≔ FOL.{|∃|};
builtin "LP.ex_intro" ≔ FOL.{|∃ᵢ|};
builtin "LP.ex_elim" ≔ FOL.{|∃ₑ|};

// HOL
builtin "LP.arrow" ≔ HOL.{|⤳|};
builtin "LP.arrowd" ≔ HOL.{|⤳d|};

// Eq
builtin "LP.eq" ≔ Eq.{|=|};
builtin "LP.eq_refl" ≔ Eq.eq_refl;
builtin "LP.ind_eq" ≔ Eq.ind_eq;

// Poly
builtin "LP.Scheme" ≔ Poly.Scheme;
builtin "LP.Els" ≔ Poly.{|τₛ|};
builtin "LP.mono" ≔ Poly.{|↑|};
builtin "LP.poly" ≔ Poly.{|∀ₛ|};
builtin "LP.forall_set" ≔ Poly.{|∀ₚ|};

// PolyEpsilon
builtin "LP.poly_eps" ≔ PolyEpsilon.{|εₚ|};
builtin "LP.poly_eps_spec" ≔ PolyEpsilon.{|εₚᵢ|};

// Bool
builtin "_root_.Bool" ≔ Bool.{|𝔹|};
builtin "_root_.Bool" ≔ Bool.bool;
builtin "_root_.Bool.true" ≔ Bool.true;
builtin "_root_.Bool.false" ≔ Bool.false;
builtin "LP.ind_Bool" ≔ Bool.{|ind_𝔹|};
builtin "LP.istrue" ≔ Bool.istrue;
builtin "_root_.Bool.not" ≔ Bool.not;
builtin "_root_.Bool.or" ≔ Bool.or;
builtin "_root_.Bool.and" ≔ Bool.and;
builtin "LP.xorb" ≔ Bool.xorb;
builtin "LP.bool_if" ≔ Bool.if;

// Classic
builtin "_root_.Classical.em" ≔ Classic.em;

// Comp
builtin "_root_.Ordering" ≔ Comp.Comp;
builtin "_root_.Ordering" ≔ Comp.comp;
builtin "_root_.Ordering.eq" ≔ Comp.Eq;
builtin "_root_.Ordering.lt" ≔ Comp.Lt;
builtin "_root_.Ordering.gt" ≔ Comp.Gt;
builtin "LP.ind_Comp" ≔ Comp.ind_Comp;
builtin "LP.isEq" ≔ Comp.isEq;
builtin "LP.isLt" ≔ Comp.isLt;
builtin "LP.isGt" ≔ Comp.isGt;
builtin "LP.isLe" ≔ Comp.isLe;
builtin "LP.isGe" ≔ Comp.isGe;
builtin "LP.opp" ≔ Comp.opp;
builtin "LP.case_Comp" ≔ Comp.case_Comp;

// Nat
builtin "_root_.Nat" ≔ Nat.{|ℕ|};
builtin "_root_.Nat" ≔ Nat.nat;
builtin "_root_.Nat.zero" ≔ Nat._0;
builtin "_root_.Nat.succ" ≔ Nat.{|+1|};
builtin "LP.ind_Nat" ≔ Nat.{|ind_ℕ|};
builtin "LP.is0" ≔ Nat.is0;
builtin "LP.pred" ≔ Nat.{|∸1|};
builtin "LP.eqn" ≔ Nat.eqn;
builtin "LP.add" ≔ Nat.{|+|};
builtin "LP.even" ≔ Nat.even;
builtin "LP.sub" ≔ Nat.{|-|};
builtin "LP.mul" ≔ Nat.{|*|};
builtin "LP.le" ≔ Nat.{|≤|};
builtin "LP.max" ≔ Nat.max;
builtin "LP.min" ≔ Nat.min;
builtin "LP.pow" ≔ Nat.{|^|};
builtin "LP.fact" ≔ Nat.!;
builtin "LP.div2" ≔ Nat.div2;
builtin "LP.shiftl" ≔ Nat.{|<<<|};
builtin "LP.shiftr" ≔ Nat.{|>>>|};
builtin "LP.bitwise" ≔ Nat.bitwise;
builtin "LP.testbit" ≔ Nat.testbit;

// Option
builtin "_root_.Option" ≔ Option.option;
builtin "LP.none" ≔ Option.none;
builtin "LP.some" ≔ Option.some;

// Prod
builtin "_root_.Prod" ≔ Prod.Prod;
builtin "_root_.Prod" ≔ Prod.{|×|};
builtin "LP.pair" ≔ Prod.{|‚|};
builtin "LP.ind_Prod" ≔ Prod.ind_Prod;
builtin "LP.fst" ≔ Prod.{|₁|};
builtin "LP.snd" ≔ Prod.{|₂|};

// Coprod
builtin "_root_.Sum" ≔ Coprod.Sum;
builtin "_root_.Sum" ≔ Coprod.sum;
builtin "LP.inl" ≔ Coprod.inl;
builtin "LP.inr" ≔ Coprod.inr;
builtin "LP.ind_Sum" ≔ Coprod.ind_Sum;
builtin "LP.sum_case" ≔ Coprod.sum_case;
builtin "LP.is_inl" ≔ Coprod.is_inl;

// DepProd
builtin "LP.DProd" ≔ DepProd.DProd;
builtin "LP.DProd" ≔ DepProd.dprod;
builtin "LP.dpair" ≔ DepProd.dpair;
builtin "LP.ind_DProd" ≔ DepProd.ind_DProd;
builtin "LP.proj1" ≔ DepProd.{|proj₁|};
builtin "LP.proj2" ≔ DepProd.{|proj₂|};
builtin "LP.transport" ≔ DepProd.transport;
builtin "LP.eq_dpair" ≔ DepProd.eq_dpair;

// Subset
builtin "LP.Subset" ≔ Subset.Subset;
builtin "LP.mk" ≔ Subset.mk;
builtin "LP.ind_Subset" ≔ Subset.ind_Subset;
builtin "LP.elt" ≔ Subset.elt;
builtin "LP.prf" ≔ Subset.prf;
builtin "LP.subset" ≔ Subset.subset;

// String
builtin "_root_.String" ≔ String.String;
builtin "_root_.String" ≔ String.string;

// Univ
builtin "LP.L" ≔ Univ.L;
builtin "LP.L.prop" ≔ Univ.prop;
builtin "LP.L.set" ≔ Univ.set_;
builtin "LP.U" ≔ Univ.U;
builtin "LP.η" ≔ Univ.{|η|};

// Tactic
builtin "LP.Tactic" ≔ Tactic.Tactic;
builtin "LP.Tactic.tac_admit" ≔ Tactic.{|#admit|};
builtin "LP.Tactic.tac_all_hyps" ≔ Tactic.{|#all_hyps|};
builtin "LP.Tactic.tac_apply" ≔ Tactic.{|#apply|};
builtin "LP.Tactic.tac_assume" ≔ Tactic.{|#assume|};
builtin "LP.Tactic.tac_assumption" ≔ Tactic.{|#assumption|};
builtin "LP.Tactic.tac_change" ≔ Tactic.{|#change|};
builtin "LP.Tactic.seq" ≔ Tactic.{|&|};
builtin "LP.Tactic.tac_fail" ≔ Tactic.{|#fail|};
builtin "LP.Tactic.tac_first_hyp" ≔ Tactic.{|#first_hyp|};
builtin "LP.Tactic.tac_focus" ≔ Tactic.{|#focus|};
builtin "LP.Tactic.tac_generalize" ≔ Tactic.{|#generalize|};
builtin "LP.Tactic.tac_have" ≔ Tactic.{|#have|};
builtin "LP.Tactic.tac_induction" ≔ Tactic.{|#induction|};
builtin "LP.Tactic.tac_orelse" ≔ Tactic.{|#orelse|};
builtin "LP.Tactic.tac_print" ≔ Tactic.{|#print|};
builtin "LP.Tactic.tac_refine" ≔ Tactic.{|#refine|};
builtin "LP.Tactic.tac_reflexivity" ≔ Tactic.{|#reflexivity|};
builtin "LP.Tactic.tac_remove" ≔ Tactic.{|#remove|};
builtin "LP.Tactic.tac_repeat" ≔ Tactic.{|#repeat|};
builtin "LP.Tactic.tac_rewrite" ≔ Tactic.{|#rewrite|};
builtin "LP.Tactic.tac_set" ≔ Tactic.{|#set|};
builtin "LP.Tactic.tac_simplify" ≔ Tactic.{|#simplify|};
builtin "LP.Tactic.tac_simplify_beta" ≔ Tactic.{|#simplify_beta|};
builtin "LP.Tactic.tac_solve" ≔ Tactic.{|#solve|};
builtin "LP.Tactic.tac_symmetry" ≔ Tactic.{|#symmetry|};
builtin "LP.Tactic.tac_try" ≔ Tactic.{|#try|};
builtin "LP.Tactic.tac_why3" ≔ Tactic.{|#why3|};
builtin "LP.Tactic.tac_with_goal" ≔ Tactic.{|#with_goal|};
builtin "LP.times" ≔ Tactic.times;

// Epsilon
builtin "LP.eps" ≔ Epsilon.{|ε|};
builtin "LP.eps_spec" ≔ Epsilon.{|εᵢ|};

// Pos
builtin "LP.Pos" ≔ Pos.{|ℙ|};
builtin "LP.Pos" ≔ Pos.pos;
builtin "LP.Pos.I" ≔ Pos.I;
builtin "LP.Pos.O" ≔ Pos.O;
builtin "LP.Pos.H" ≔ Pos.H;
builtin "LP.ind_Pos" ≔ Pos.{|ind_ℙ|};
builtin "LP.isI" ≔ Pos.isI;
builtin "LP.isO" ≔ Pos.isO;
builtin "LP.isH" ≔ Pos.isH;
builtin "LP.projO" ≔ Pos.projO;
builtin "LP.projI" ≔ Pos.projI;
builtin "LP.succ" ≔ Pos.succ;
builtin "LP.val" ≔ Pos.nat;
builtin "LP.padd" ≔ Pos.add;
builtin "LP.add_carry" ≔ Pos.add_carry;
builtin "LP.pos_pred_double" ≔ Pos.pos_pred_double;
builtin "LP.compare_acc" ≔ Pos.compare_acc;
builtin "LP.pmul" ≔ Pos.mul;

// Z
builtin "LP.Z" ≔ Z.{|ℤ|};
builtin "LP.Z" ≔ Z.int;
builtin "LP.Z.Z0" ≔ Z.Z0;
builtin "LP.Z.Zpos" ≔ Z.Zpos;
builtin "LP.Z.Zneg" ≔ Z.Zneg;
builtin "LP.ind_Z" ≔ Z.{|ind_ℤ|};
builtin "LP.isZ0" ≔ Z.isZ0;
builtin "LP.isZpos" ≔ Z.isZpos;
builtin "LP.isZneg" ≔ Z.isZneg;
builtin "LP.sgn" ≔ Z.sgn;
builtin "LP.zopp" ≔ Z.{|—|};
builtin "LP.double" ≔ Z.double;
builtin "LP.succ_double" ≔ Z.succ_double;
builtin "LP.pred_double" ≔ Z.pred_double;
builtin "LP.pos_sub" ≔ Z.sub;
builtin "LP.zadd" ≔ Z.{|+|};
builtin "LP.zmul" ≔ Z.{|*|};
builtin "LP.power_pos" ≔ Z.power_pos;
builtin "LP.zpow" ≔ Z.{|^|};
builtin "LP.zcmp" ≔ Z.{|≐|};

// N
builtin "LP.N" ≔ N.N;
builtin "LP.N" ≔ N.{|𝕟2|};
builtin "LP.N.N0" ≔ N.N0;
builtin "LP.N.Npos" ≔ N.Npos;
builtin "LP.ind_N" ≔ N.ind_N;
builtin "LP.isN0" ≔ N.isN0;
builtin "LP.isNpos" ≔ N.isNpos;
builtin "LP.projNpos" ≔ N.projNpos;
builtin "LP.nsucc" ≔ N.succ;
builtin "LP.pos_pred_N" ≔ N.pos_pred_N;
builtin "LP.npred" ≔ N.pred;
builtin "LP.ndouble" ≔ N.double;
builtin "LP.nsucc_double" ≔ N.succ_double;
builtin "LP.npred_double" ≔ N.pred_double;
builtin "LP.ndiv2" ≔ N.div2;
builtin "LP.nval" ≔ N.nat;
builtin "LP.of_nat" ≔ N.of_nat;
builtin "LP.nadd" ≔ N.add;
builtin "LP.mask" ≔ N.mask;
builtin "LP.mask" ≔ N.msk;
builtin "LP.mask.IsNul" ≔ N.IsNul;
builtin "LP.mask.IsPos" ≔ N.IsPos;
builtin "LP.mask.IsNeg" ≔ N.IsNeg;
builtin "LP.ind_mask" ≔ N.ind_mask;
builtin "LP.double_mask" ≔ N.double_mask;
builtin "LP.succ_double_mask" ≔ N.succ_double_mask;
builtin "LP.double_pred_mask" ≔ N.double_pred_mask;
builtin "LP.sub_mask" ≔ N.sub_mask;
builtin "LP.sub_mask_carry" ≔ N.sub_mask_carry;
builtin "LP.mask_to_N" ≔ N.mask_to_N;
builtin "LP.nsub" ≔ N.sub;
builtin "LP.nmul" ≔ N.mul;
builtin "LP.ncmp" ≔ N.compare;

// List
builtin "_root_.List" ≔ List.{|𝕃|};
builtin "_root_.List" ≔ List.list;
builtin "LP.nil" ≔ List.{|□|};
builtin "LP.cons" ≔ List.{|⸬|};
builtin "LP.ind_List" ≔ List.{|ind_𝕃|};
builtin "LP.is_nil" ≔ List.{|is□|};
builtin "LP.head" ≔ List.head;
builtin "LP.behead" ≔ List.behead;
builtin "LP.eql" ≔ List.eql;
builtin "LP.size" ≔ List.size;
builtin "LP.cat" ≔ List.{|++|};
builtin "LP.nseq" ≔ List.nseq;
builtin "LP.ncons" ≔ List.ncons;
builtin "LP.catrev" ≔ List.catrev;
builtin "LP.rcons" ≔ List.rcons;
builtin "LP.Arr" ≔ List.Arr;
builtin "LP.seqn_acc" ≔ List.seqn_acc;
builtin "LP.iota" ≔ List.iota;
builtin "LP.indexes" ≔ List.indexes;
builtin "LP.last" ≔ List.last;
builtin "LP.belast" ≔ List.belast;
builtin "LP.nth" ≔ List.nth;
builtin "LP.set_nth" ≔ List.set_nth;
builtin "LP.incr_nth" ≔ List.incr_nth;
builtin "LP.zip" ≔ List.zip;
builtin "LP.unzip1" ≔ List.unzip1;
builtin "LP.unzip2" ≔ List.unzip2;
builtin "LP.all2" ≔ List.all2;
builtin "LP.drop" ≔ List.drop;
builtin "LP.take" ≔ List.take;
builtin "LP.mem" ≔ List.{|∈|};
builtin "LP.index" ≔ List.index;
builtin "LP.has" ≔ List.has;
builtin "LP.lall" ≔ List.all;
builtin "LP.find" ≔ List.find;
builtin "LP.count" ≔ List.count;
builtin "LP.is_constant" ≔ List.is_constant;
builtin "LP.uniq" ≔ List.uniq;
builtin "LP.subseq" ≔ List.subseq;
builtin "LP.incl" ≔ List.{|⊆|};
builtin "LP.is_prefix" ≔ List.is_prefix;
builtin "LP.is_infix" ≔ List.is_infix;
builtin "LP.infix_index" ≔ List.infix_index;
builtin "LP.filter" ≔ List.filter;
builtin "LP.rem_nth" ≔ List.rem_nth;
builtin "LP.undup" ≔ List.undup;
builtin "LP.undup_first" ≔ List.undup_first;
builtin "LP.map" ≔ List.map;
builtin "LP.nths" ≔ List.nths;
builtin "LP.foldr" ≔ List.foldr;
builtin "LP.foldl" ≔ List.foldl;
builtin "LP.split" ≔ List.split;
builtin "LP.merge" ≔ List.merge;
builtin "LP.mergesort" ≔ List.mergesort;
builtin "LP.size_mergesort" ≔ List.size_mergesort;
builtin "LP.count_mergesort" ≔ List.count_mergesort;

// Quotient
builtin "LP.Quot" ≔ Quotient.Quot;
builtin "LP.Quot" ≔ Quotient.{|⫽|};
builtin "LP.cl" ≔ Quotient.cl;
builtin "LP.ind_Quot" ≔ Quotient.ind_Quot;
builtin "LP.sound" ≔ Quotient.sound;
builtin "LP.lift" ≔ Quotient.lift;
builtin "LP.cl" ≔ Quotient.class;

// Impred
builtin "Prop" ≔ Impred.o;

// PropExt
builtin "LP.propExt" ≔ PropExt.propExt;

// FunExt
builtin "LP.funExt" ≔ FunExt.funExt;

// Conj
builtin "LP.conj" ≔ Conj.conj;

// Disj
builtin "LP.disj" ≔ Disj.disj;

// NaryFun
builtin "LP.VSet" ≔ NaryFun.VSet;
builtin "LP.VSet.vnil" ≔ NaryFun.{|◃|};
builtin "LP.VSet.vcons" ≔ NaryFun.{|▹|};
builtin "LP.ind_VSet" ≔ NaryFun.ind_VSet;
builtin "LP.vtl" ≔ NaryFun.tl;
builtin "LP.vcst" ≔ NaryFun.vcst;
builtin "LP.nfun" ≔ NaryFun.fun;
builtin "LP.Endo" ≔ NaryFun.Endo;
builtin "LP.nlift" ≔ NaryFun.lift;
builtin "LP.nlift2" ≔ NaryFun.lift2;
builtin "LP.ncong" ≔ NaryFun.cong;
builtin "LP.nsubst" ≔ NaryFun.subst;
builtin "LP.nquant" ≔ NaryFun.{|quantₙ|};

// BHK
builtin "Prop" ≔ BHK.Prop;
builtin "LP.BHK_True" ≔ BHK.{|⊤|};
builtin "LP.BHK_False" ≔ BHK.{|⊥|};
builtin "LP.imp" ≔ BHK.{|⇒|};
builtin "Not" ≔ BHK.{|¬|};
builtin "LP.BHK_And" ≔ BHK.{|∧|};
builtin "LP.BHK_Or" ≔ BHK.{|∨|};
builtin "LP.all" ≔ BHK.{|∀|};
builtin "LP.BHK_Exist" ≔ BHK.{|∃|};
