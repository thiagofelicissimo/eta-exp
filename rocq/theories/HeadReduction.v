From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction ParallelBeta ParallelEta.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * Head reduction

  Root-only β-steps, where functional redexes have a variable as
  argument. *)

Reserved Notation "t →h u" (at level 70).

Inductive red_head : term → term → Prop :=

| head_app_lam A r y :
    app (lam A r) (var y) →h r <[ (var y) .. ]

| head_pi1_pair r1 r2 :
    pi1 (pair r1 r2) →h r1

| head_pi2_pair r1 r2 :
    pi2 (pair r1 r2) →h r2

where "t →h u" := (red_head t u).

Notation "t →h* u" := (clos_refl_trans term red_head t u) (at level 70).

Lemma head_app_lam' A r y v :
  v = r <[ (var y) .. ] →
  app (lam A r) (var y) →h v.
Proof.
  intros ->. constructor.
Qed.

Lemma subst_up_shift_var_zero t :
  (upRen_term_term S ⋅ t) <[ (var 0) .. ] = t.
Proof.
  rasimpl. rewrite (ext_term _ var).
  - apply instId'_term.
  - intros []. all: reflexivity.
Qed.

(** ** Inversion for [⇛η] on introductions (Lemma 6.2)

  In the paper, the bound variable of [η(w) = λz. w z] is renamed to the
  bound variable [x] of [λx.s]. With de Bruijn indices this is automatic:
  if [w = λ r''] then [η(w) = λ ((λ (↑r'')) 0)], which head-reduces to
  [λ r''] under the binder. *)

Lemma pred_eta_lam_inv Γ A s v T :
  Γ ⊢ lam A s ⇛η v : T →
  ∃ B s'' s1,
    T = A ⇒ B ∧
    v = lam A s'' ∧
    Γ ,, A ⊢ s ⇛η s1 : B ∧
    s'' →h* s1.
Proof.
  intros h. remember (lam A s) as t eqn:e.
  induction h in s, e |- *.
  all: try discriminate.
  - inversion e. subst.
    do 3 eexists. split. 2: split. 3: split.
    1,2: reflexivity.
    + eassumption.
    + apply rt_refl.
  - edestruct IHh as (B & r'' & s1 & -> & -> & hs & hr). 1: eassumption.
    do 3 eexists. split. 2: split. 3: split.
    + reflexivity.
    + cbn. reflexivity.
    + eassumption.
    + eapply rt_trans. 2: eassumption.
      apply rt_step. cbn. apply head_app_lam'.
      symmetry. apply subst_up_shift_var_zero.
Qed.

Lemma pred_eta_pair_inv Γ s u v T :
  Γ ⊢ pair s u ⇛η v : T →
  ∃ A B s'' u'' s1 u1,
    T = A ⊗ B ∧
    v = pair s'' u'' ∧
    Γ ⊢ s ⇛η s1 : A ∧
    s'' →h* s1 ∧
    Γ ⊢ u ⇛η u1 : B ∧
    u'' →h* u1.
Proof.
  intros h. remember (pair s u) as t eqn:e.
  induction h in s, u, e |- *.
  all: try discriminate.
  - inversion e. subst.
    do 6 eexists. intuition (try eassumption ; try reflexivity ; try apply rt_refl).
  - edestruct IHh as (A' & B' & s'' & u'' & s1 & u1 & -> & -> & hs & hs' & hu & hu').
    1: eassumption.
    do 6 eexists. split. 2: split. 3: split. 4: split. 5: split.
    + reflexivity.
    + cbn. reflexivity.
    + eassumption.
    + eapply rt_trans. 2: eassumption.
      apply rt_step. constructor.
    + eassumption.
    + eapply rt_trans. 2: eassumption.
      apply rt_step. constructor.
Qed.

(** The substitution of a variable for a variable is a renaming. *)

Lemma subst_var_ren r y :
  r <[ (var y) .. ] = (scons y id) ⋅ r.
Proof.
  rewrite rinstInst'_term. apply ext_term. intros []. all: reflexivity.
Qed.

(** ** Parallel β-reduction absorbs head reduction (Lemma 6.3) *)

Lemma pred_beta_absorb_step s r p :
  s →h r →
  r ⇛β p →
  s ⇛β p.
Proof.
  intros hs hr. destruct hs.
  - rewrite subst_var_ren in hr.
    apply pred_beta_ren_reflect in hr as (r' & hr & ->).
    eapply pbeta_app_lam'.
    + eassumption.
    + constructor.
    + symmetry. apply subst_var_ren.
  - constructor. assumption.
  - constructor. assumption.
Qed.

Theorem pred_beta_absorb s r p :
  s →h* r →
  r ⇛β p →
  s ⇛β p.
Proof.
  intros hs. induction hs in p |- *.
  - apply pred_beta_absorb_step. assumption.
  - auto.
  - eauto.
Qed.
