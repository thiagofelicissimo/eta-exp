(** * Injectivity of spines at non-negative types (Section 14.1) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl AbstractRewriting Levels.
From DTT Require Algorithm.

Module Make (Import L : Levels).

Include Algorithm.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Spine comparison (Definition 14.1)

  Two spines are compared by comparing their principal arguments, and by converting
  their other immediate subterms, at the types given by the annotations. *)

Inductive spine_cmp (Γ : ctx) : term → term → Prop :=

| sc_var x :
    spine_cmp Γ (var x) (var x)

| sc_app i j A B t u A' B' t' u' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    spine_cmp Γ t t' →
    Γ ⊢< i > u ≡ u' : A →
    spine_cmp Γ (app i j A B t u) (app i j A' B' t' u')

| sc_pi1 i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    spine_cmp Γ t t' →
    spine_cmp Γ (pi1 i j A B t) (pi1 i j A' B' t')

| sc_pi2 i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    spine_cmp Γ t t' →
    spine_cmp Γ (pi2 i j A B t) (pi2 i j A' B' t')

| sc_rec l P t a b P' t' a' b' :
    Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
    spine_cmp Γ t t' →
    Γ ⊢< l > a ≡ a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b ≡ b' : P <[ psucc ] →
    spine_cmp Γ (rec l P t a b) (rec l P' t' a' b').

Notation "Γ ⊢ t ∼ u" := (spine_cmp Γ t u) (at level 50, t, u at next level).

(** ** Basic properties (Lemma 14.2) *)

Lemma conv_zero_subst Γ l P P' :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
  Γ ⊢< lsucc l > P <[ zero .. ] ≡ P' <[ zero .. ] : Sort l.
Proof.
  intros h. eapply conv_subst1. 1: exact h.
  assert (hc : ⊢ Γ ,, (lzero , Nat)) by (eapply validity_conv_ctx ; eassumption).
  inversion hc. subst.
  apply conv_refl. constructor. assumption.
Qed.

Lemma spine_cmp_spine Γ t u :
  Γ ⊢ t ∼ u →
  spine t ∧ spine u.
Proof.
  intros h. induction h. all: split. all: constructor. all: apply IHh.
Qed.

Lemma spine_cmp_sym Γ t u :
  Γ ⊢ t ∼ u →
  Γ ⊢ u ∼ t.
Proof.
  intros h. induction h.
  - constructor.
  - constructor. 3: assumption.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: eassumption. apply conv_sym. assumption.
  - constructor. 3: assumption.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - constructor. 3: assumption.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - constructor. 2: assumption.
    + apply conv_sym. assumption.
    + eapply conv_conv. 1: (apply conv_sym ; eassumption). apply conv_zero_subst. assumption.
    + eapply conv_in_ctx_conv. 1: (apply ctx_conv_rec ; eassumption).
      eapply conv_conv. 1: (apply conv_sym ; eassumption). apply conv_psucc. assumption.
Qed.

Lemma spine_cmp_trans Γ t u v :
  Γ ⊢ t ∼ u →
  Γ ⊢ u ∼ v →
  Γ ⊢ t ∼ v.
Proof.
  intros h. induction h in v |- *. all: intros h'. all: inversion h'. all: subst.
  - constructor.
  - constructor. 3: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv. 1: eassumption. apply conv_sym. assumption.
  - constructor. 3: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - constructor. 3: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - constructor. 2: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv. 1: eassumption. apply conv_zero_subst. apply conv_sym. assumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_in_ctx_conv. 1: (apply ctx_conv_rec ; apply conv_sym ; eassumption).
      eapply conv_conv. 1: eassumption. apply conv_psucc. apply conv_sym. assumption.
Qed.

(** Spine comparison implies conversion. *)
Lemma spine_cmp_sound Γ l t u T :
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. induction h in l, T, ht |- *.
  1: (apply conv_refl ; assumption).
  all: apply type_inv in ht. all: inversion ht. all: subst.
  all: eapply conv_conv ; [ | apply conv_sym ; eassumption ].
  - econstructor. all: eauto.
  - econstructor. all: eauto.
  - econstructor. all: eauto.
  - econstructor. all: eauto.
Qed.

Section SpineInjectivity.

Context `{HI : Injectivity}.

(** ** Spine comparison of reducts (Lemma 14.3) *)

(** Lemma 14.3(1) *)
Lemma pbeta_spine_cmp Γ l t u T :
  spine t →
  Γ ⊢< l > t : T →
  t ⇛β u →
  Γ ⊢ t ∼ u.
Proof.
  intros hs. induction hs in l, T, u |- *. all: intros ht hu.
  all: apply type_inv in ht. all: inversion ht. all: subst.
  all: inversion hu. all: subst.
  all: try solve [ match goal with h : spine _ |- _ => inversion h end ].
  - constructor.
  - constructor. 3: eauto.
    all: eapply pred_beta_conv. all: eassumption.
  - constructor. 3: eauto.
    all: eapply pred_beta_conv. all: eassumption.
  - constructor. 3: eauto.
    all: eapply pred_beta_conv. all: eassumption.
  - constructor. 2: eauto.
    all: eapply pred_beta_conv. all: eassumption.
Qed.

Lemma spine_cmp_refl Γ l t T :
  spine t →
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ t.
Proof.
  intros hs ht. eapply pbeta_spine_cmp. 1,2: eassumption. apply pred_beta_refl.
Qed.

Lemma pbeta_star_spine_cmp Γ l t u T :
  spine t →
  Γ ⊢< l > t : T →
  t ⇛β* u →
  Γ ⊢ t ∼ u.
Proof.
  intros hs ht h. apply clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - eapply spine_cmp_refl. all: eassumption.
  - eapply spine_cmp_trans.
    + eapply pbeta_spine_cmp. all: eassumption.
    + apply ih.
      * eapply pred_beta_spine. all: eassumption.
      * eapply pred_beta_typing. all: eassumption.
Qed.

(** Lemma 14.3(2) *)
Lemma peta_star_spine_cmp Γ l v s T :
  spine s →
  Γ ⊢< l > v : T →
  Γ ⊢< l > v ⇛η* s : T →
  Γ ⊢ v ∼ s.
Proof.
  intros hs. induction hs in l, v, T |- *. all: intros hv h.
  - apply peta_star_inv_var in h. subst. constructor.
  - eapply peta_star_inv_app in h as (A0 & B0 & t0 & u0 & -> & hA & hB & ht & hu).
    apply type_inv in hv. inversion hv. subst.
    constructor. 3: eauto.
    all: eapply peta_star_conv. all: eassumption.
  - eapply peta_star_inv_pi1 in h as (A0 & B0 & t0 & -> & hA & hB & ht).
    apply type_inv in hv. inversion hv. subst.
    constructor. 3: eauto.
    all: eapply peta_star_conv. all: eassumption.
  - eapply peta_star_inv_pi2 in h as (A0 & B0 & t0 & -> & hA & hB & ht).
    apply type_inv in hv. inversion hv. subst.
    constructor. 3: eauto.
    all: eapply peta_star_conv. all: eassumption.
  - eapply peta_star_inv_rec in h as (P0 & t0 & a0 & b0 & -> & hP & ht & ha & hb).
    apply type_inv in hv. inversion hv. subst.
    constructor. 2: eauto.
    all: eapply peta_star_conv. all: eassumption.
Qed.

(** Lemma 14.3(3) *)
Lemma annirr_spine_cmp Γ l s s' T :
  spine s →
  Γ ⊢< l > s ≈ s' : T →
  Γ ⊢ s ∼ s'.
Proof.
  intros hs. induction hs in l, s', T |- *. all: intros h.
  - apply ai_var_inv in h. subst. constructor.
  - eapply ai_app_inv in h as (A' & B' & t' & u' & -> & hA & hB & ht & hu & _ & _).
    constructor. 1,2: assumption.
    + eauto.
    + apply annirr_conv. assumption.
  - eapply ai_pi1_inv in h as (A' & B' & t' & -> & hA & hB & ht & _ & _).
    constructor. 1,2: assumption. eauto.
  - eapply ai_pi2_inv in h as (A' & B' & t' & -> & hA & hB & ht & _ & _).
    constructor. 1,2: assumption. eauto.
  - eapply ai_rec_inv in h as (P' & t' & a' & b' & -> & hP & ht & ha & hb & _ & _).
    constructor. 2: eauto.
    all: apply annirr_conv. all: assumption.
Qed.

(** ** Reducts of spines at non-negative types (Lemma 14.4, generalising Lemma 10.9(2))

  A type is non-negative when it has no negative canonical form. *)

Lemma pred_be_spine_step_nonneg Γ l T t u :
  (∀ h, ¬ neg Γ T h) →
  pred_be Γ l t u T →
  (∃ S, t ⇛β* S ∧ spine S) →
  ∃ S, u ⇛β* S ∧ spine S.
Proof.
  intros hT h (S0 & hS0 & hs0). destruct h as [[_ h] | h].
  - destruct (strip _ _ (proj1 (diamond_commute _) ltac:(intros ? ? ? ? ? ; eapply pred_beta_diamond ; eassumption))
      _ _ _ h hS0) as (t3 & hu3 & hS3).
    exists t3. split. 1: assumption. eapply pred_beta_spine. all: eassumption.
  - pose proof (peta_typing_l _ _ _ _ _ h) as ht.
    destruct (strip _ _ (commute_sym _ _ (pbeta_peta_commute Γ l T)) _ _ _ h
      (pbeta_star_typed _ _ _ _ _ ht hS0)) as (X & huX & hX).
    apply typed_pbeta_star in huX.
    destruct (peta_spine_etas _ _ _ _ _ hs0 hX) as (H & c & S' & -> & hH & hS' & hcS').
    destruct hH as [| h0 H hh _].
    + exists S'. split. 2: assumption. eapply rt_trans. 1: exact huX.
      apply red_beta_star_pred_beta_star. exact hcS'.
    + exfalso. eapply hT. exact hh.
Qed.

(** Lemma 14.4 *)
Lemma spine_reducts_nonneg Γ l T S w :
  (∀ h, ¬ neg Γ T h) →
  rtc pred_be Γ l T S w →
  spine S →
  ∃ S', w ⇛β* S' ∧ spine S'.
Proof.
  intros hT h hS.
  assert (gen : (∃ S', S ⇛β* S' ∧ spine S') → ∃ S', w ⇛β* S' ∧ spine S').
  2:{ apply gen. exists S. split. 1: apply rt_refl. assumption. }
  clear hS. induction h as [t u h | | t u v _ ih1 _ ih2].
  - eapply pred_be_spine_step_nonneg. all: eassumption.
  - auto.
  - auto.
Qed.

(** ** Injectivity of spines at non-negative types (Theorem 14.5) *)

(** A spine related by [⇛βη*] to a spine [R] is compared with [R]. *)
Lemma spine_cmp_reduct Γ l T S R :
  Γ ⊢< l > S : T →
  spine S →
  spine R →
  rtc pred_be Γ l T S R →
  Γ ⊢ S ∼ R.
Proof.
  intros hS hsS hsR h.
  destruct (postponement_gen _ _ _ _ _ hS h) as (V & s' & s'' & hSV & hVs' & hRs'' & hs's'').
  assert (hR : Γ ⊢< l > R : T).
  { eapply validity_conv_right. eapply rtc_be_sound. 1: exact hS.
    eapply rtc_pred_be_red_be. exact h. }
  assert (hs'' : spine s'') by (eapply pred_beta_star_spine ; eassumption).
  assert (hs' : spine s').
  { eapply erase_spine. 1: exact hs''. symmetry. eapply annirr_erase. eassumption. }
  assert (hV : Γ ⊢< l > V : T).
  { eapply validity_conv_right. eapply pred_beta_star_conv. 1: exact hS. exact hSV. }
  eapply spine_cmp_trans. 1: (eapply pbeta_star_spine_cmp ; eassumption).
  eapply spine_cmp_trans. 1: (eapply peta_star_spine_cmp ; eassumption).
  eapply spine_cmp_trans. 1: (eapply annirr_spine_cmp ; eassumption).
  apply spine_cmp_sym. eapply pbeta_star_spine_cmp. all: eassumption.
Qed.

(** Theorem 14.5 *)
Theorem spine_injectivity Γ l T S S' :
  (∀ h, ¬ neg Γ T h) →
  spine S →
  spine S' →
  Γ ⊢< l > S ≡ S' : T →
  Γ ⊢ S ∼ S'.
Proof.
  intros hT hS hS' h.
  destruct (church_rosser _ _ _ _ _ h) as (w & hSw & hS'w).
  apply red_be_star_pred_be in hSw, hS'w.
  destruct (spine_reducts_nonneg _ _ _ _ _ hT hSw hS) as (R & hwR & hR).
  assert (hw : Γ ⊢< l > w : T).
  { eapply validity_conv_right. eapply rtc_be_sound.
    2: (eapply rtc_pred_be_red_be ; exact hSw). eapply validity_conv_left. eassumption. }
  assert (hwR' : rtc pred_be Γ l T w R).
  { apply typed_pbeta_star_pred_be. apply pbeta_star_typed. all: assumption. }
  eapply spine_cmp_trans.
  - eapply spine_cmp_reduct. 2,3: eassumption.
    + eapply validity_conv_left. eassumption.
    + eapply rt_trans. all: eassumption.
  - apply spine_cmp_sym. eapply spine_cmp_reduct. 2,3: eassumption.
    + eapply validity_conv_right. eassumption.
    + eapply rt_trans. all: eassumption.
Qed.

End SpineInjectivity.

End Make.
