From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction ParallelBeta ParallelEta HeadReduction.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * Commutation of [⇛β] and [⇛η] (Theorem 8.1) *)

(** Common conclusion of the cases where the expansions at the root are
    kept on the β side and added on the η side. *)

Lemma commute_eta_n Γ A n t' c c' :
  Γ ⊢ t' ⇛η c' : A →
  c ⇛β c' →
  Γ ⊢ t' ⇛η eta_n A n c' : A ∧ eta_n A n c ⇛β eta_n A n c'.
Proof.
  intros h1 h2. split.
  - apply pred_eta_eta_n. assumption.
  - apply pred_beta_eta_n_cong. assumption.
Qed.

Theorem commutation Γ t t' t'' T :
  t ⇛β t' →
  Γ ⊢ t ⇛η t'' : T →
  ∃ t''', Γ ⊢ t' ⇛η t''' : T ∧ t'' ⇛β t'''.
Proof.
  intros h. induction h in Γ, T, t'' |- *.
  all: intros hη.
  - (* variable *)
    eexists. split. 1: eassumption.
    apply pred_beta_refl.
  - (* abstraction *)
    apply pred_eta_lam_inv in hη as (B & s'' & s1 & -> & -> & hs1 & hs'').
    edestruct IHh as (s2 & h2 & h2'). 1: eassumption.
    exists (lam A s2). split.
    + constructor. assumption.
    + constructor. eapply pred_beta_absorb. all: eassumption.
  - (* application *)
    apply pred_eta_inv in hη as (n & c & hc & ->).
    inversion hc. subst.
    edestruct IHh1 as (t2 & ht2 & ht2'). 1: eassumption.
    edestruct IHh2 as (u2 & hu2 & hu2'). 1: eassumption.
    eexists. apply (commute_eta_n _ _ n _ _ (app t2 u2)).
    + econstructor. all: eassumption.
    + constructor. all: assumption.
  - (* pair *)
    apply pred_eta_pair_inv in hη
      as (A1 & B1 & t0 & u0 & t1 & u1 & -> & -> & ht1 & ht0 & hu1 & hu0).
    edestruct IHh1 as (t2 & ht2 & ht2'). 1: eassumption.
    edestruct IHh2 as (u2 & hu2 & hu2'). 1: eassumption.
    exists (pair t2 u2). split.
    + constructor. all: assumption.
    + constructor. all: eapply pred_beta_absorb. all: eassumption.
  - (* first projection *)
    apply pred_eta_inv in hη as (n & c & hc & ->).
    inversion hc. subst.
    edestruct IHh as (t2 & ht2 & ht2'). 1: eassumption.
    eexists. apply (commute_eta_n _ _ n _ _ (pi1 t2)).
    + econstructor. eassumption.
    + constructor. assumption.
  - (* second projection *)
    apply pred_eta_inv in hη as (n & c & hc & ->).
    inversion hc. subst.
    edestruct IHh as (t2 & ht2 & ht2'). 1: eassumption.
    eexists. apply (commute_eta_n _ _ n _ _ (pi2 t2)).
    + econstructor. eassumption.
    + constructor. assumption.
  - (* unit *)
    eexists. split. 1: eassumption.
    apply pred_beta_refl.
  - (* zero *)
    eexists. split. 1: eassumption.
    apply pred_beta_refl.
  - (* successor *)
    pose proof hη as hA. apply pred_eta_typing_l in hA. inversion hA. subst.
    apply pred_eta_inv_not_negative in hη. 2: apply not_negative_nat.
    inversion hη. subst.
    edestruct IHh as (t2 & ht2 & ht2'). 1: eassumption.
    exists (succ t2). split.
    + constructor. assumption.
    + constructor. assumption.
  - (* recursor *)
    apply pred_eta_inv in hη as (k & c & hc & ->).
    inversion hc. subst.
    edestruct IHh1 as (n2 & hn2 & hn2'). 1: eassumption.
    edestruct IHh2 as (a2 & ha2 & ha2'). 1: eassumption.
    edestruct IHh3 as (b2 & hb2 & hb2'). 1: eassumption.
    eexists. apply (commute_eta_n _ _ k _ _ (rec T n2 a2 b2)).
    + econstructor. all: eassumption.
    + constructor. all: assumption.
  - (* functional β *)
    apply pred_eta_inv in hη as (n & c & hc & ->).
    inversion hc. subst.
    match goal with
    | h : _ ⊢ lam _ _ ⇛η _ : _ |- _ =>
      apply pred_eta_lam_inv in h as (B' & s'' & s1 & e & -> & hs1 & hs'')
    end.
    inversion e. subst.
    edestruct IHh1 as (s2 & hs2 & hs2'). 1: eassumption.
    edestruct IHh2 as (u2 & hu2 & hu2'). 1: eassumption.
    eexists. apply (commute_eta_n _ _ n _ _ (s2 <[ u2 .. ])).
    + eapply pred_eta_subst_one. all: eassumption.
    + constructor.
      * eapply pred_beta_absorb. all: eassumption.
      * assumption.
  - (* first projection β *)
    apply pred_eta_inv in hη as (n & c & hc & ->).
    inversion hc. subst.
    match goal with
    | h : _ ⊢ pair _ _ ⇛η _ : _ |- _ =>
      apply pred_eta_pair_inv in h
        as (A1 & B1 & t0 & u0 & t1 & u1 & e & -> & ht1 & ht0 & hu1 & hu0)
    end.
    inversion e. subst.
    edestruct IHh as (t2 & ht2 & ht2'). 1: eassumption.
    eexists. apply (commute_eta_n _ _ n _ _ t2).
    + assumption.
    + constructor. eapply pred_beta_absorb. all: eassumption.
  - (* second projection β *)
    apply pred_eta_inv in hη as (n & c & hc & ->).
    inversion hc. subst.
    match goal with
    | h : _ ⊢ pair _ _ ⇛η _ : _ |- _ =>
      apply pred_eta_pair_inv in h
        as (A1 & B1 & t0 & u0 & t1 & u1 & e & -> & ht1 & ht0 & hu1 & hu0)
    end.
    inversion e. subst.
    edestruct IHh as (u2 & hu2 & hu2'). 1: eassumption.
    eexists. apply (commute_eta_n _ _ n _ _ u2).
    + assumption.
    + constructor. eapply pred_beta_absorb. all: eassumption.
  - (* zero β *)
    apply pred_eta_inv in hη as (n & c & hc & ->).
    inversion hc. subst.
    match goal with
    | h : _ ⊢ zero ⇛η _ : _ |- _ =>
      apply pred_eta_inv_not_negative in h ; [ | apply not_negative_nat ] ;
      inversion h ; subst
    end.
    edestruct IHh as (a2 & ha2 & ha2'). 1: eassumption.
    eexists. apply (commute_eta_n _ _ n _ _ a2).
    + assumption.
    + constructor. assumption.
  - (* successor β *)
    apply pred_eta_inv in hη as (k & c & hc & ->).
    inversion hc. subst.
    match goal with
    | h : _ ⊢ succ _ ⇛η _ : _ |- _ =>
      apply pred_eta_inv_not_negative in h ; [ | apply not_negative_nat ] ;
      inversion h ; subst
    end.
    edestruct IHh1 as (n2 & hn2 & hn2'). 1: eassumption.
    edestruct IHh2 as (a2 & ha2 & ha2'). 1: eassumption.
    edestruct IHh3 as (b2 & hb2 & hb2'). 1: eassumption.
    eexists. apply (commute_eta_n _ _ k _ _ (b2 <[ scons (rec T n2 a2 b2) (n2 ..) ])).
    + eapply pred_eta_subst_two. 1,2: eassumption.
      econstructor. all: eassumption.
    + constructor. all: assumption.
Qed.
