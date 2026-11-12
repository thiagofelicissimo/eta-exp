(** * Weak head normal forms at non-negative types (Section 11) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl AbstractRewriting Levels.
From DTT Require Postponement.

Module Make (Import L : Levels).

Include Postponement.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** Head comparison of reducts (Lemma 11.1), postponement to weak head normal forms
  (Lemma 11.2), reducts of spines at non-negative types (Lemma 11.3), reducts of weak
  head normal forms (Lemma 11.4), terms convertible to a weak head normal form
  (Lemma 11.5), and the non-confusion of spines and canonical types (Corollary 11.6). *)

Lemma pred_beta_shape t u s :
  t ⇛β u →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros h. destruct h. all: cbn. all: congruence.
Qed.

Lemma pred_beta_star_shape t u s :
  t ⇛β* u →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros h. induction h. all: eauto using pred_beta_shape.
Qed.

(** The parallel β-reducts of a spine are spines. *)
Lemma pred_beta_spine t u :
  spine t →
  t ⇛β u →
  spine u.
Proof.
  intros h. induction h in u |- *. all: intros hu. all: inversion hu. all: subst.
  all: try solve [ match goal with h : spine _ |- _ => inversion h end ].
  all: constructor. all: eauto.
Qed.

Lemma pred_beta_star_spine t u :
  spine t →
  t ⇛β* u →
  spine u.
Proof.
  intros h hu. induction hu. all: eauto using pred_beta_spine.
Qed.

Section Canonical.

Context `{HI : Injectivity}.

Lemma neg_sort Γ T h k :
  neg Γ T h →
  Γ ⊢< lsucc (lsucc k) > T ≡ Sort k : Sort (lsucc k) →
  False.
Proof.
  intros hh hT.
  eapply neg_conv in hh. 2: eassumption.
  destruct hh as [hh hN].
  eapply injectivity in hN.
  - destruct hh. all: inversion hN.
  - constructor.
  - destruct hh. all: constructor.
Qed.

Lemma pbeta_star_typed Γ l T a b :
  Γ ⊢< l > a : T →
  a ⇛β* b →
  clos_refl_trans term (λ x y, Γ ⊢< l > x ⇛β y : T) a b.
Proof.
  intros ha h. apply clos_rt_rt1n_iff in h.
  induction h as [a | a a1 b h1 h ih].
  - apply rt_refl.
  - eapply rt_trans. 1: (apply rt_step ; split ; [ eapply pred_beta_conv ; eassumption | eassumption ]).
    apply ih. eapply pred_beta_typing. all: eassumption.
Qed.

Lemma typed_pbeta_star_pred_be Γ l T a b :
  clos_refl_trans term (λ x y, Γ ⊢< l > x ⇛β y : T) a b →
  rtc pred_be Γ l T a b.
Proof.
  intros h. induction h.
  - apply rt_step. left. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma rtc_pred_be_red_be Γ l T t u :
  rtc pred_be Γ l T t u →
  Γ ⊢< l > t →βη* u : T.
Proof.
  intros h. induction h. 2: apply rt_refl.
  - apply pred_be_red_be. assumption.
  - eapply rt_trans. all: eassumption.
Qed.

(** ** Weak head normal forms at non-negative types

  A type is non-negative when it has no negative canonical form (Section 4.2). *)

Lemma whnf_nonneg Γ l V T :
  (∀ h, ¬ neg Γ T h) →
  Γ ⊢< l > V : T →
  whnf V →
  canonical V ∨ V = zero ∨ (∃ u, V = succ u) ∨ spine V.
Proof.
  intros hT hV hw. destruct hw as [C hC | i j A B t | i j A B a b | k | | u | t hs].
  - auto.
  - exfalso. apply type_inv in hV. inversion hV. subst.
    apply (hT (Pi i j A B)). split. 1: constructor. cbn. eassumption.
  - exfalso. apply type_inv in hV. inversion hV. subst.
    apply (hT (Sigma i j A B)). split. 1: constructor. cbn. eassumption.
  - exfalso. apply type_inv in hV. inversion hV. subst.
    apply (hT (Unit k)). split. 1: constructor. cbn. eassumption.
  - auto.
  - eauto.
  - auto.
Qed.

Lemma canonical_type_inv Γ l C T :
  canonical C →
  Γ ⊢< l > C : T →
  ∃ k, l = lsucc k ∧ Γ ⊢< lsucc l > T ≡ Sort k : Sort l.
Proof.
  intros hC h. destruct hC. all: apply type_inv in h. all: inversion h. all: subst.
  all: eexists ; split ; [ reflexivity | eassumption ].
Qed.

(** ** Head comparison of reducts (Lemma 11.1) *)

Lemma pbeta_spine_cmp Γ l t u T :
  spine t →
  Γ ⊢< l > t : T →
  t ⇛β u →
  Γ ⊢ t ∼ne u.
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

(** Lemma 11.1(1) *)
Lemma pbeta_head_cmp Γ l t u T :
  whnf t →
  Γ ⊢< l > t : T →
  t ⇛β u →
  Γ ⊢ t ∼ u.
Proof.
  intros hw. destruct hw as [C hC | | | | | | t hs].
  7:{ intros ht hu. apply hc_ne. eapply pbeta_spine_cmp. all: eassumption. }
  1: destruct hC.
  all: intros ht hu. all: apply type_inv in ht. all: inversion ht. all: subst.
  all: inversion hu. all: subst. all: constructor. all: eapply pred_beta_conv. all: eassumption.
Qed.

Lemma head_cmp_refl Γ l t T :
  whnf t →
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ t.
Proof.
  intros hs ht. eapply pbeta_head_cmp. 1,2: eassumption. apply pred_beta_refl.
Qed.

Lemma pbeta_star_head_cmp Γ l t u T :
  whnf t →
  Γ ⊢< l > t : T →
  t ⇛β* u →
  Γ ⊢ t ∼ u.
Proof.
  intros hs ht h. apply clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - eapply head_cmp_refl. all: eassumption.
  - pose proof (pbeta_head_cmp _ _ _ _ _ hs ht h1) as c.
    eapply head_cmp_trans. 1: exact c.
    apply ih.
    + exact (proj2 (head_cmp_whnf _ _ _ c)).
    + eapply pred_beta_typing. all: eassumption.
Qed.

Lemma peta_star_spine_cmp Γ l v s T :
  spine s →
  Γ ⊢< l > v : T →
  Γ ⊢< l > v ⇛η* s : T →
  Γ ⊢ v ∼ne s.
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

(** Lemma 11.1(2) *)
Lemma peta_star_head_cmp Γ l v s T :
  (∀ h, ¬ neg Γ T h) →
  whnf s →
  Γ ⊢< l > v : T →
  Γ ⊢< l > v ⇛η* s : T →
  Γ ⊢ v ∼ s.
Proof.
  intros hT hw hv h.
  pose proof (peta_star_conv _ _ _ _ _ hv h) as hvs.
  assert (hs : Γ ⊢< l > s : T) by (eapply validity_conv_right ; eassumption).
  destruct (whnf_nonneg _ _ _ _ hT hs hw) as [hC | [-> | [(u & ->) | hsp]]].
  - destruct (canonical_shape _ hC) as (sh & e).
    pose proof (shape_canonical _ _ (peta_star_inv_shape _ _ _ _ _ _ h e)) as hvC.
    destruct (canonical_type_inv _ _ _ _ hC hs) as (k & -> & hTk).
    apply canonical_conv_head_cmp. eapply injectivity. 1,2: assumption.
    eapply conv_conv. 1: exact hvs. exact hTk.
  - apply peta_star_inv_zero in h. subst. constructor.
  - destruct (peta_star_inv_succ _ _ _ _ _ h) as (v' & -> & hv').
    constructor. eapply peta_star_conv. 2: exact hv'.
    apply type_inv in hv. inversion hv. assumption.
  - apply hc_ne. eapply peta_star_spine_cmp. all: eassumption.
Qed.

(** ** Postponement to weak head normal forms (Lemma 11.2) *)

(** Lemma 11.2 *)

Lemma postponement_head Γ l T t W :
  (∀ h, ¬ neg Γ T h) →
  whnf W →
  Γ ⊢< l > t : T →
  rtc pred_be Γ l T t W →
  ∃ v, t ⇛β* v ∧ Γ ⊢ v ∼ W.
Proof.
  intros hT hW ht h.
  destruct (postponement_gen _ _ _ _ _ ht h) as (v & s' & s'' & htv & hvs' & hWs'' & hs's'').
  assert (hWt : Γ ⊢< l > W : T).
  { eapply validity_conv_right. eapply rtc_be_sound. 1: exact ht.
    eapply rtc_pred_be_red_be. exact h. }
  pose proof (pbeta_star_head_cmp _ _ _ _ _ hW hWt hWs'') as c1.
  pose proof (proj2 (head_cmp_whnf _ _ _ c1)) as hs''.
  pose proof (annirr_head_cmp _ _ _ _ _ hs'' (annirr_sym _ _ _ _ _ hs's'')) as c2.
  pose proof (proj2 (head_cmp_whnf _ _ _ c2)) as hs'.
  assert (hv : Γ ⊢< l > v : T).
  { eapply validity_conv_right. eapply pred_beta_star_conv. 1: exact ht. exact htv. }
  exists v. split. 1: assumption.
  eapply head_cmp_trans. 1: (eapply peta_star_head_cmp ; eassumption).
  eapply head_cmp_trans. 1: (apply head_cmp_sym ; exact c2).
  apply head_cmp_sym. exact c1.
Qed.

(** ** Reducts of weak head normal forms (Lemmas 11.3 and 11.4) *)

Lemma peta_nonneg_shape Γ l T t u s :
  (∀ h, ¬ neg Γ T h) →
  Γ ⊢< l > t ⇛η u : T →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros hT h e.
  destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  destruct hH as [| h' H hh _].
  - cbn [etas]. rewrite (pcong_shape_eq _ _ _ _ _ hc). assumption.
  - exfalso. eapply hT. exact hh.
Qed.

Lemma canonical_reducts Γ l T C w :
  (∀ h, ¬ neg Γ T h) →
  rtc pred_be Γ l T C w →
  canonical C →
  canonical w.
Proof.
  intros hT h hC. destruct (canonical_shape _ hC) as (s & e).
  apply (shape_canonical _ s). clear hC.
  induction h as [a b [[_ h] | h] | | ]. all: eauto.
  - eapply pred_beta_shape. all: eassumption.
  - eapply peta_nonneg_shape. all: eassumption.
Qed.

Lemma zero_reducts Γ l T a w :
  rtc pred_be Γ l T a w →
  a = zero →
  w = zero.
Proof.
  intros h. induction h as [a b h | | a b c _ ih1 _ ih2]. all: intros ->.
  - destruct h as [[_ h] | h].
    + inversion h. reflexivity.
    + eapply peta_zero_inv. eassumption.
  - reflexivity.
  - apply ih2. apply ih1. reflexivity.
Qed.

Lemma succ_reducts Γ l T a w :
  rtc pred_be Γ l T a w →
  (∃ u, a = succ u) →
  ∃ u, w = succ u.
Proof.
  intros h. induction h as [a b h | | a b c _ ih1 _ ih2]. all: intros (u & ->).
  - destruct h as [[_ h] | h].
    + inversion h. eauto.
    + destruct (peta_succ_inv _ _ _ _ _ h) as (u' & -> & _). eauto.
  - eauto.
  - eauto.
Qed.

Lemma typed_pbeta_star Γ l T a b :
  clos_refl_trans term (λ x y, Γ ⊢< l > x ⇛β y : T) a b →
  a ⇛β* b.
Proof.
  intros h. induction h as [a b [_ h] | | ].
  - apply rt_step. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma pred_be_spine_step Γ l T t u :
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

(** Lemma 11.3 *)
Lemma spine_reducts Γ l T S w :
  (∀ h, ¬ neg Γ T h) →
  rtc pred_be Γ l T S w →
  spine S →
  ∃ S', w ⇛β* S' ∧ spine S'.
Proof.
  intros hT h hS.
  assert (gen : (∃ S', S ⇛β* S' ∧ spine S') → ∃ S', w ⇛β* S' ∧ spine S').
  2:{ apply gen. exists S. split. 1: apply rt_refl. assumption. }
  clear hS. induction h as [t u h | | t u v _ ih1 _ ih2].
  - eapply pred_be_spine_step. all: eassumption.
  - auto.
  - auto.
Qed.

(** Lemma 11.4 *)
Lemma reducts_head Γ l T V w :
  (∀ h, ¬ neg Γ T h) →
  whnf V →
  Γ ⊢< l > V : T →
  rtc pred_be Γ l T V w →
  ∃ W, w ⇛β* W ∧ whnf W.
Proof.
  intros hT hV hVt h.
  destruct (whnf_nonneg _ _ _ _ hT hVt hV) as [hC | [-> | [hs | hs]]].
  - exists w. split. 1: apply rt_refl. apply whnf_can. eapply canonical_reducts. all: eassumption.
  - exists w. split. 1: apply rt_refl. rewrite (zero_reducts _ _ _ _ _ h eq_refl). apply whnf_zero.
  - destruct (succ_reducts _ _ _ _ _ h hs) as (u & ->).
    exists (succ u). split. 1: apply rt_refl. apply whnf_succ.
  - destruct (spine_reducts _ _ _ _ _ hT h hs) as (S' & hwS' & hS').
    exists S'. split. 1: assumption. apply whnf_ne. assumption.
Qed.

(** ** Terms convertible to a weak head normal form (Lemma 11.5) *)

(** Lemma 11.5 *)
Lemma conv_head Γ l T t V :
  (∀ h, ¬ neg Γ T h) →
  whnf V →
  Γ ⊢< l > t ≡ V : T →
  ∃ v, t ⇛β* v ∧ Γ ⊢ v ∼ V.
Proof.
  intros hT hV h.
  assert (ht : Γ ⊢< l > t : T) by (eapply validity_conv_left ; eassumption).
  assert (hVt : Γ ⊢< l > V : T) by (eapply validity_conv_right ; eassumption).
  destruct (church_rosser _ _ _ _ _ h) as (w & htw & hVw).
  apply red_be_star_pred_be in htw, hVw.
  destruct (reducts_head _ _ _ _ _ hT hV hVt hVw) as (W & hwW & hW).
  assert (hw : Γ ⊢< l > w : T).
  { eapply validity_conv_right. eapply rtc_be_sound. 1: exact ht.
    eapply rtc_pred_be_red_be. exact htw. }
  assert (hwW' : rtc pred_be Γ l T w W).
  { apply typed_pbeta_star_pred_be. apply pbeta_star_typed. all: assumption. }
  destruct (postponement_head _ _ _ _ _ hT hW ht (rt_trans _ _ _ _ _ htw hwW')) as (v & htv & hvW).
  destruct (postponement_head _ _ _ _ _ hT hW hVt (rt_trans _ _ _ _ _ hVw hwW')) as (vV & hVvV & hvVW).
  exists v. split. 1: assumption.
  eapply head_cmp_trans. 1: exact hvW. apply head_cmp_sym.
  eapply head_cmp_trans. 2: exact hvVW.
  eapply pbeta_star_head_cmp. all: eassumption.
Qed.

(** ** Non-confusion of spines and canonical types (Corollary 11.6) *)

Lemma nonneg_sort Γ k :
  ⊢ Γ →
  ∀ h, ¬ neg Γ (Sort k) h.
Proof.
  intros hΓ h hh. eapply neg_sort. 1: exact hh. apply conv_refl. constructor. assumption.
Qed.

Lemma spine_canonical_conv Γ l S C :
  Γ ⊢< lsucc l > S ≡ C : Sort l →
  spine S →
  canonical C →
  False.
Proof.
  intros h hS hC.
  destruct (conv_head _ _ _ _ _ (nonneg_sort _ _ (validity_conv_ctx _ _ _ _ _ h)) (whnf_can _ hC) h)
    as (v & hSv & hvC).
  pose proof (proj1 (head_cmp_spine _ _ _ hvC) (pred_beta_star_spine _ _ hS hSv)) as hs.
  destruct hs. all: inversion hC.
Qed.

(** Universes, [Nat] and the types convertible to a positive canonical type or a spine
  are non-negative. *)
Lemma pos_or_spine_nonneg Γ l T V :
  Γ ⊢< lsucc l > T ≡ V : Sort l →
  pos_or_spine V →
  ∀ h, ¬ neg Γ T h.
Proof.
  intros hTV hV h hh.
  pose proof (neg_conv _ _ _ _ _ hh hTV) as hV'.
  destruct hV as [| k | V hs].
  - eapply neg_nat. 1: exact hV'. apply conv_refl. constructor.
    eapply validity_ty_ctx. eapply validity_conv_left. eassumption.
  - eapply neg_sort. 1: exact hV'. apply conv_refl. constructor.
    eapply validity_ty_ctx. eapply validity_conv_left. eassumption.
  - destruct hV' as [hh' hV'].
    eapply spine_canonical_conv. 1: exact hV'. 1: exact hs.
    destruct hh'. all: constructor.
Qed.

End Canonical.

End Make.
