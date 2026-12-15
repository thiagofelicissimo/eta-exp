(** * The algorithm (Section 3.1, Definition 3.1) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require WeakHeadReduction.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export WeakHeadReductionL := WeakHeadReduction.Make L U.

Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** The types at which neutral forms are long normal forms: positive canonical types
  and whnes. *)
Inductive pos_or_whne : term → Prop :=
| pos_nat : pos_or_whne Nat
| pos_sort l : pos_or_whne (Sort l)
| pos_whne T : whne T → pos_or_whne T.

#[export] Hint Constructors pos_or_whne : core.

(** ** The algorithm (Definition 3.1)

  [Γ ⊢ t ↘nf v : T] means that [t] normalises to [v] at type [T], [Γ ⊢ t ↘nfw v : C] that
  [t] normalises to [v] at the weak-head normal type [C], [Γ ⊢ m ↘ne n : T] that the
  whne [m] normalises to [n] and has type [T], and [Γ ⊢ m ↘new n : C] that the whne
  [m] normalises to [n] and has the weak-head normal type [C]. The rules have no
  typing premises. In the rule for dependent function types, the fresh variable is
  [var 0], and the term is weakened. *)

Reserved Notation "Γ ⊢ t ↘nf v : A" (at level 50, t, v, A at next level).
Reserved Notation "Γ ⊢ t ↘nfw v : A" (at level 50, t, v, A at next level).
Reserved Notation "Γ ⊢ t ↘ne v : A" (at level 50, t, v, A at next level).
Reserved Notation "Γ ⊢ t ↘new v : A" (at level 50, t, v, A at next level).

Inductive algo : ctx → term → term → term → Prop :=
| algo_whnf Γ t v T C :
    T ↘w C →
    Γ ⊢ t ↘nfw v : C →
    Γ ⊢ t ↘nf v : T

with algow : ctx → term → term → term → Prop :=
| algow_pi Γ i j A B t v :
    Γ ,, (i , A) ⊢ app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0) ↘nf v : B →
    Γ ⊢ t ↘nfw lam i j A B v : Pi i j A B
| algow_unit Γ l t :
    unit_on = true →
    Γ ⊢ t ↘nfw star l : Unit l
| algow_sigma Γ i j A B t v1 v2 :
    Γ ⊢ pi1 i j A B t ↘nf v1 : A →
    Γ ⊢ pi2 i j A B t ↘nf v2 : B <[ (pi1 i j A B t) .. ] →
    Γ ⊢ t ↘nfw pair i j A B v1 v2 : Sigma i j A B
| algow_zero Γ t :
    t ↘w zero →
    Γ ⊢ t ↘nfw zero : Nat
| algow_succ Γ t m v :
    t ↘w succ m →
    Γ ⊢ m ↘nf v : Nat →
    Γ ⊢ t ↘nfw succ v : Nat
| algow_sort Γ l t k :
    t ↘w Sort k →
    Γ ⊢ t ↘nfw Sort k : Sort l
| algow_unit_ty Γ l t k :
    unit_on = true →
    t ↘w Unit k →
    Γ ⊢ t ↘nfw Unit k : Sort l
| algow_nat Γ l t :
    t ↘w Nat →
    Γ ⊢ t ↘nfw Nat : Sort l
| algow_pi_ty Γ l t i j A B vA vB :
    t ↘w Pi i j A B →
    Γ ⊢ A ↘nf vA : Sort i →
    Γ ,, (i , A) ⊢ B ↘nf vB : Sort j →
    Γ ⊢ t ↘nfw Pi i j vA vB : Sort l
| algow_sigma_ty Γ l t i j A B vA vB :
    t ↘w Sigma i j A B →
    Γ ⊢ A ↘nf vA : Sort i →
    Γ ,, (i , A) ⊢ B ↘nf vB : Sort j →
    Γ ⊢ t ↘nfw Sigma i j vA vB : Sort l
| algow_ne Γ t s n C T :
    pos_or_whne C →
    t ↘w s →
    whne s →
    Γ ⊢ s ↘ne n : T →
    Γ ⊢ t ↘nfw n : C

with algo_ne : ctx → term → term → term → Prop :=
| algo_var Γ x l A :
    Γ ∋< l > x : A →
    Γ ⊢ var x ↘ne var x : A
| algo_app Γ i j A B i' j' A' B' m q n v :
    Γ ⊢ m ↘new n : Pi i j A B →
    Γ ⊢ q ↘nf v : A →
    Γ ⊢ app i' j' A' B' m q ↘ne app i j A B n v : B <[ q .. ]
| algo_pi1 Γ i j A B i' j' A' B' m n :
    Γ ⊢ m ↘new n : Sigma i j A B →
    Γ ⊢ pi1 i' j' A' B' m ↘ne pi1 i j A B n : A
| algo_pi2 Γ i j A B i' j' A' B' m n :
    Γ ⊢ m ↘new n : Sigma i j A B →
    Γ ⊢ pi2 i' j' A' B' m ↘ne pi2 i j A B n : B <[ (pi1 i j A B m) .. ]
| algo_rec Γ l P m a b n V v1 v2 :
    Γ ⊢ m ↘new n : Nat →
    Γ ,, (lzero , Nat) ⊢ P ↘nf V : Sort l →
    Γ ⊢ a ↘nf v1 : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢ b ↘nf v2 : P <[ psucc ] →
    Γ ⊢ rec l P m a b ↘ne rec l V n v1 v2 : P <[ m .. ]

with algo_new : ctx → term → term → term → Prop :=
| algo_new_whnf Γ m n T C :
    Γ ⊢ m ↘ne n : T →
    T ↘w C →
    Γ ⊢ m ↘new n : C

where "Γ ⊢ t ↘nf v : A" := (algo Γ t v A)
and "Γ ⊢ t ↘nfw v : A" := (algow Γ t v A)
and "Γ ⊢ t ↘ne v : A" := (algo_ne Γ t v A)
and "Γ ⊢ t ↘new v : A" := (algo_new Γ t v A).

Scheme algo_mut := Induction for algo Sort Prop
with algow_mut := Induction for algow Sort Prop
with algo_ne_mut := Induction for algo_ne Sort Prop
with algo_new_mut := Induction for algo_new Sort Prop.

Combined Scheme algo_mutind from algo_mut, algow_mut, algo_ne_mut, algo_new_mut.

End Make.
