(** * Completeness of the algorithm (Sections 4.2 to 4.5)

  Section 4 only depends on the statement of the key lemma (Lemma 4.3), proved in
  Sections 5 to 7. *)

From Stdlib Require Import Utf8 List Arith Lia Wf_nat Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require KeyLemma.

Module Make (Import L : Levels) (Import U : UnitTypes).

(** Sections 5 to 7 come before this file, but are not imported: their functor is
  applied as [K], of which this file only imports the part shared with Section 4 (the
  files up to HeadComparison.v, Section 4.1), and the only declaration of Sections 5
  to 7 that it uses is the key lemma, [K.known_head_whnf]. *)
Module K := KeyLemma.Make L U.
Module Export Shared :=
  K.WeakHeadFactorisationL.BetaEtaL.ParallelBetaL.ParallelEtaL.ReductionL.NegativeTypesL.HeadComparisonL.

Import ListNotations.
Import CombineNotations.

Set Default Goal Selector "!".

Section Algorithm.

Context `{HI : Injectivity}.

(** ** The key lemma (Lemma 4.3), proved in KeyLemma.v *)

Lemma key_lemma Γ l T t w :
  (∀ h, ¬ neg Γ T h) →
  whnf w →
  Γ ⊢< l > t ≡ w : T →
  ∃ s, t ↘w s ∧ Γ ⊢ s ∼ w.
Proof.
  exact (K.known_head_whnf Γ l T t w).
Qed.

(** ** Injectivity of whnfs (Corollary 4.4) *)

(** Corollary 4.4 *)
Corollary whnf_injectivity Γ l T w w' :
  (∀ h, ¬ neg Γ T h) →
  whnf w →
  whnf w' →
  Γ ⊢< l > w ≡ w' : T →
  Γ ⊢ w ∼ w'.
Proof.
  intros hT hw hw' h.
  destruct (key_lemma _ _ _ _ _ hT hw' h) as (s & [hws _] & hsw').
  pose proof (whnf_refl _ _ hw hws). subst.
  exact hsw'.
Qed.

(** Non-confusion of whnes and canonical types, a consequence of Corollary 4.4
  (Section 4.2). *)

Lemma whne_canonical_conv Γ l S C :
  Γ ⊢< lsucc l > S ≡ C : Sort l →
  whne S →
  canonical C →
  False.
Proof.
  intros h hS hC.
  pose proof (whnf_injectivity _ _ _ _ _ (nonneg_sort _ _ (validity_conv_ctx _ _ _ _ _ h))
    (whnf_ne _ hS) (whnf_can _ hC) h) as hSC.
  pose proof (proj1 (head_cmp_whne _ _ _ hSC) hS) as hs.
  destruct hs. all: inversion hC.
Qed.

(** Universes, [Nat] and the types convertible to a positive canonical type or a whne
  are non-negative. *)
Lemma pos_or_whne_nonneg Γ l T V :
  Γ ⊢< lsucc l > T ≡ V : Sort l →
  pos_or_whne V →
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
    eapply whne_canonical_conv. 1: exact hV'. 1: exact hs.
    destruct hh'. all: constructor.
Qed.


(** ** Weak head normalisation at non-negative types (Lemma 4.3) *)

Lemma red_w_nf_conv Γ l t u T :
  Γ ⊢< l > t : T →
  t ↘w u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht [h _]. eapply red_w_star_conv. all: eassumption.
Qed.

(** Instances of Lemma 4.3 used in the proof of completeness. *)

Lemma canonical_whnf Γ l T C :
  Γ ⊢< lsucc l > T ≡ C : Sort l →
  canonical C →
  ∃ C', T ↘w C' ∧ canonical C' ∧ canonical_conv Γ C' C.
Proof.
  intros h hC.
  destruct (key_lemma _ _ _ _ _ (nonneg_sort _ _ (validity_conv_ctx _ _ _ _ _ h)) (whnf_can _ hC) h)
    as (C' & hTC' & hC').
  exists C'. split. 1: assumption. apply head_cmp_canonical_conv. all: assumption.
Qed.

Lemma nonneg_nat Γ :
  ⊢ Γ →
  ∀ h, ¬ neg Γ Nat h.
Proof.
  intros hΓ h hh. eapply neg_nat. 1: exact hh. apply conv_refl. constructor. assumption.
Qed.

Lemma zero_whnf Γ t :
  Γ ⊢< lzero > t ≡ zero : Nat →
  t ↘w zero.
Proof.
  intros h.
  destruct (key_lemma _ _ _ _ _ (nonneg_nat _ (validity_conv_ctx _ _ _ _ _ h)) whnf_zero h)
    as (s & hts & hs).
  inversion hs. all: subst.
  all: try solve [ match goal with h : _ ⊢ _ ∼ne _ |- _ => inversion h end ].
  all: try solve [ match goal with h : canonical_conv _ _ _ |- _ => inversion h end ].
  assumption.
Qed.

Lemma succ_whnf Γ t u :
  Γ ⊢< lzero > t ≡ succ u : Nat →
  ∃ s, t ↘w succ s ∧ Γ ⊢< lzero > s ≡ u : Nat.
Proof.
  intros h.
  destruct (key_lemma _ _ _ _ _ (nonneg_nat _ (validity_conv_ctx _ _ _ _ _ h)) (whnf_succ _) h)
    as (s & hts & hs).
  inversion hs. all: subst.
  all: try solve [ match goal with h : _ ⊢ _ ∼ne _ |- _ => inversion h end ].
  all: try solve [ match goal with h : canonical_conv _ _ _ |- _ => inversion h end ].
  eauto.
Qed.

Lemma whne_whnf Γ l T t S :
  (∀ h, ¬ neg Γ T h) →
  Γ ⊢< l > t ≡ S : T →
  whne S →
  ∃ s, t ↘w s ∧ Γ ⊢ s ∼ S.
Proof.
  intros hT h hS. eapply key_lemma. 1,3: eassumption. apply whnf_ne. assumption.
Qed.

(** The types of neutral long normal forms (neutral case of the proof of Theorem 4.7). *)
Lemma neutral_type_whnf Γ l T V :
  Γ ⊢< lsucc l > T ≡ V : Sort l →
  pos_or_whne V →
  ∃ C, T ↘w C ∧ pos_or_whne C.
Proof.
  intros h hV. destruct hV as [| k | V hs].
  - destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hTC & _ & hCV).
    inversion hCV. subst. exists Nat. split. 1: assumption. constructor.
  - destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hTC & _ & hCV).
    inversion hCV. subst. exists (Sort k). split. 1: assumption. constructor.
  - destruct (whne_whnf _ _ _ _ _ (nonneg_sort _ _ (validity_conv_ctx _ _ _ _ _ h)) h hs)
      as (C & hTC & hCs).
    exists C. split. 1: assumption.
    apply pos_whne. exact (proj2 (head_cmp_whne _ _ _ hCs) hs).
Qed.

Lemma whnf_sort Γ l T k :
  Γ ⊢< lsucc l > T ≡ Sort k : Sort l →
  T ↘w Sort k.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. assumption.
Qed.

Lemma whnf_unit Γ l T k :
  Γ ⊢< lsucc l > T ≡ Unit k : Sort l →
  T ↘w Unit k.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. assumption.
Qed.

Lemma whnf_nat Γ l T :
  Γ ⊢< lsucc l > T ≡ Nat : Sort l →
  T ↘w Nat.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. assumption.
Qed.

Lemma whnf_pi Γ l T i j A0 B0 :
  Γ ⊢< lsucc l > T ≡ Pi i j A0 B0 : Sort l →
  ∃ A B, T ↘w Pi i j A B ∧ Γ ⊢< lsucc i > A ≡ A0 : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B0 : Sort j.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. eauto.
Qed.

Lemma whnf_sigma Γ l T i j A0 B0 :
  Γ ⊢< lsucc l > T ≡ Sigma i j A0 B0 : Sort l →
  ∃ A B, T ↘w Sigma i j A B ∧ Γ ⊢< lsucc i > A ≡ A0 : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B0 : Sort j.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. eauto.
Qed.

(** The body of the η-expansion of [t] at [Π i j A B]. *)
Definition ebody i j A B t :=
  app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0).

Lemma ebody_conv Γ i j A B t u :
  Γ ⊢< lmax i j > t ≡ u : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ ebody i j A B u : B.
Proof.
  intros h.
  assert (hPi : Γ ⊢< lsucc (lmax i j) > Pi i j A B : Sort (lmax i j)).
  { eapply validity_ty_ty. eapply validity_conv_left. eassumption. }
  destruct (pi_ty_inv _ _ _ _ _ _ hPi) as (_ & hA & hB).
  pose proof (conv_weak _ _ _ _ _ i A h hA) as hw.
  pose proof (ty_weak _ _ _ _ i A hPi hA) as hPi'.
  cbn in hw, hPi'.
  destruct (pi_ty_inv _ _ _ _ _ _ hPi') as (_ & hA' & hB').
  unfold ebody. eapply meta_conv_conv.
  1: eapply conv_app.
  - exact hA'.
  - apply conv_refl. exact hA'.
  - apply conv_refl. exact hB'.
  - exact hw.
  - apply conv_refl. econstructor. 1: (eapply validity_ty_ctx ; exact hA'). constructor.
  - apply ren_up_subst_var0.
Qed.

(** ** Soundness (Lemma 4.5) *)

Lemma ebody_typing Γ i j A B t :
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t : B.
Proof.
  intros h. eapply validity_conv_left. apply ebody_conv. apply conv_refl. assumption.
Qed.

(** The type of a neutral normal form is convertible to any type of the whne. *)
Lemma sound_ne_retype Γ l m n C T0 :
  Γ ⊢ne< l > n : C ∧ Γ ⊢< l > m ≡ n : C →
  Γ ⊢< l > m : T0 →
  Γ ⊢< lsucc l > C ≡ T0 : Sort l ∧ Γ ⊢ne< l > n : T0 ∧ Γ ⊢< l > m ≡ n : T0.
Proof.
  intros (hn & hmn) hm.
  destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_left _ _ _ _ _ hmn) hm) as [hC _].
  split. 2: split.
  - exact hC.
  - eapply ne_conv. all: eassumption.
  - eapply conv_conv. all: eassumption.
Qed.

(** Reduces a goal at the synthesised type to the same goal at the given type [T0]. *)
Ltac via_T0 T0 :=
  match goal with
  | |- ?Γ ⊢ne< ?l > ?n : ?T ∧ ?Γ ⊢< ?l > ?m ≡ ?n : ?T =>
    cut (Γ ⊢< lsucc l > T ≡ T0 : Sort l ∧ Γ ⊢ne< l > n : T0 ∧ Γ ⊢< l > m ≡ n : T0) ;
    [ let hT := fresh in let hn := fresh in let hmn := fresh in
      intros (hT & hn & hmn) ; split ;
      [ eapply ne_conv ; [ exact hn | apply conv_sym ; exact hT ]
      | eapply conv_conv ; [ exact hmn | apply conv_sym ; exact hT ] ] | ]
  end.

Lemma algo_sound_gen :
  (∀ Γ t v T, Γ ⊢ t ↘nf v : T → ∀ l, Γ ⊢< l > t : T →
    Γ ⊢nf< l > v : T ∧ Γ ⊢< l > t ≡ v : T) ∧
  (∀ Γ t v C, Γ ⊢ t ↘nfw v : C → ∀ l, Γ ⊢< l > t : C →
    Γ ⊢nf< l > v : C ∧ Γ ⊢< l > t ≡ v : C) ∧
  (∀ Γ m n T, Γ ⊢ m ↘ne n : T → ∀ l T0, Γ ⊢< l > m : T0 →
    Γ ⊢ne< l > n : T ∧ Γ ⊢< l > m ≡ n : T) ∧
  (∀ Γ m n C, Γ ⊢ m ↘new n : C → ∀ l T0, Γ ⊢< l > m : T0 →
    Γ ⊢ne< l > n : C ∧ Γ ⊢< l > m ≡ n : C).
Proof.
  apply algo_mutind.
  - (* whnf of the type *)
    intros Γ t v T C hTC hw ih l ht.
    assert (hTC' : Γ ⊢< lsucc l > T ≡ C : Sort l).
    { eapply red_w_nf_conv. 2: eassumption. eapply validity_ty_ty. eassumption. }
    destruct (ih l) as (hv & htv). 1: (eapply type_conv ; eassumption).
    split.
    + eapply nf_conv. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 1: eassumption. apply conv_sym. assumption.
  - (* Π *)
    intros Γ i j A B t v h ih l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hPi.
    destruct (pi_ty_inv _ _ _ _ _ _ hPi) as (-> & hA & hB).
    destruct (ih j (ebody_typing _ _ _ _ _ _ ht)) as (hv & htv).
    split.
    + constructor. all: assumption.
    + eapply conv_trans. 1: (eapply conv_eta_pi ; eassumption).
      apply conv_lam. 1: assumption.
      * apply conv_refl. assumption.
      * apply conv_refl. assumption.
      * exact htv.
  - (* unit *)
    intros Γ k t hon l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hU.
    apply type_inv in hU. inversion hU. subst. apply lsucc_inj in lvl_eq. subst.
    split.
    + constructor. 1: assumption. eapply validity_ty_ctx. eassumption.
    + apply conv_eta_unit. all: assumption.
  - (* Σ *)
    intros Γ i j A B t v1 v2 h1 ih1 h2 ih2 l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hSig.
    destruct (sigma_ty_inv _ _ _ _ _ _ hSig) as (-> & hA & hB).
    assert (hp1 : Γ ⊢< i > pi1 i j A B t : A) by (econstructor ; eassumption).
    assert (hp2 : Γ ⊢< j > pi2 i j A B t : B <[ (pi1 i j A B t) .. ]) by (econstructor ; eassumption).
    destruct (ih1 i hp1) as (hv1 & htv1).
    destruct (ih2 j hp2) as (hv2 & htv2).
    split.
    + constructor. 1-3: assumption.
      eapply nf_conv. 1: eassumption.
      eapply conv_subst1. 2: eassumption. apply conv_refl. assumption.
    + eapply conv_trans. 1: (eapply conv_eta_sigma ; eassumption).
      apply conv_pair. 1: assumption.
      * apply conv_refl. assumption.
      * apply conv_refl. assumption.
      * assumption.
      * assumption.
  - (* zero *)
    intros Γ t hw l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hN.
    apply type_inv in hN. inversion hN. subst. apply lsucc_inj in lvl_eq. subst.
    split.
    + constructor. eapply validity_ty_ctx. eassumption.
    + eapply red_w_nf_conv. all: eassumption.
  - (* successor *)
    intros Γ t m v hw h ih l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hN.
    apply type_inv in hN. inversion hN. subst. apply lsucc_inj in lvl_eq. subst.
    assert (htm : Γ ⊢< lzero > t ≡ succ m : Nat) by (eapply red_w_nf_conv ; eassumption).
    assert (hm : Γ ⊢< lzero > m : Nat).
    { pose proof (validity_conv_right _ _ _ _ _ htm) as hs. apply type_inv in hs.
      inversion hs. assumption. }
    destruct (ih lzero hm) as (hv & hmv).
    split.
    + constructor. assumption.
    + eapply conv_trans. 1: eassumption. constructor. assumption.
  - (* universe *)
    intros Γ k t k' hw l ht.
    assert (hts : Γ ⊢< l > t ≡ Sort k' : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    split.
    + constructor. eapply validity_ty_ctx. eassumption.
    + assumption.
  - (* unit type *)
    intros Γ k t k' hon hw l ht.
    assert (hts : Γ ⊢< l > t ≡ Unit k' : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    split.
    + constructor. 1: assumption. eapply validity_ty_ctx. eassumption.
    + assumption.
  - (* natural numbers *)
    intros Γ k t hw l ht.
    assert (hts : Γ ⊢< l > t ≡ Nat : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    split.
    + constructor. eapply validity_ty_ctx. eassumption.
    + assumption.
  - (* Π type *)
    intros Γ k t i j A B vA vB hw hA ihA hB ihB l ht.
    assert (hts : Γ ⊢< l > t ≡ Pi i j A B : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    destruct (ihA (lsucc i)) as (hvA & hAv). 1: assumption.
    destruct (ihB (lsucc j)) as (hvB & hBv). 1: assumption.
    split.
    + constructor. 1: assumption.
      eapply nf_conv_ctx. 1: eassumption. apply ctx_conv_ext. assumption.
    + eapply conv_trans. 1: eassumption. apply conv_pi'. all: assumption.
  - (* Σ type *)
    intros Γ k t i j A B vA vB hw hA ihA hB ihB l ht.
    assert (hts : Γ ⊢< l > t ≡ Sigma i j A B : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    destruct (ihA (lsucc i)) as (hvA & hAv). 1: assumption.
    destruct (ihB (lsucc j)) as (hvB & hBv). 1: assumption.
    split.
    + constructor. 1: assumption.
      eapply nf_conv_ctx. 1: eassumption. apply ctx_conv_ext. assumption.
    + eapply conv_trans. 1: eassumption. apply conv_sigma'. all: assumption.
  - (* neutral *)
    intros Γ t s n C T hC hts _ hs ih l ht.
    assert (hts' : Γ ⊢< l > t ≡ s : C) by (eapply red_w_nf_conv ; eassumption).
    assert (hsC : Γ ⊢< l > s : C) by (eapply validity_conv_right ; eassumption).
    destruct (sound_ne_retype _ _ _ _ _ _ (ih l C hsC) hsC) as (_ & hn & hsn).
    pose proof (validity_ty_ty _ _ _ _ ht) as hCt.
    split.
    + apply nf_ne. all: assumption.
    + eapply conv_trans. all: eassumption.
  - (* variable *)
    intros Γ x k A hx l T0 hm. via_T0 T0.
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst.
    destruct (var_unique _ _ _ _ _ _ hx var_in_ctx) as [-> ->].
    split. 2: split.
    + apply conv_sym. assumption.
    + eapply ne_conv. 1: (constructor ; eauto using validity_ty_ctx). apply conv_sym. assumption.
    + apply conv_refl. assumption.
  - (* application *)
    intros Γ i j A B i' j' A' B' m q n v hm ihm hq ihq l T0 ht. via_T0 T0.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (sound_ne_retype _ _ _ _ _ _ (ihm _ _ t_Wt) t_Wt) as (hPi & hn & hmn).
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPi) as (<- & <- & hAA & hBB).
    destruct (ihq i) as (hv & hqv). 1: (eapply type_conv ; [ eassumption | apply conv_sym ; assumption ]).
    assert (hA : Γ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
    assert (hB : Γ ,, (i , A) ⊢< lsucc j > B : Sort j) by (eapply validity_conv_left ; eassumption).
    assert (hBB' : Γ ,, (i , A') ⊢< lsucc j > B' ≡ B : Sort j).
    { apply conv_sym. eapply conv_conv_ext. 1: eassumption. assumption. }
    assert (hBq : Γ ⊢< lsucc j > B <[ q .. ] ≡ B' <[ q .. ] : Sort j).
    { eapply conv_subst1. 1: eassumption. apply conv_refl.
      eapply type_conv. 1: eassumption. apply conv_sym. assumption. }
    split. 2: split.
    + eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
    + eapply ne_conv.
      * econstructor. 1,2: eassumption.
        -- eapply ne_conv. 1: eassumption. apply conv_sym. apply conv_pi'. all: assumption.
        -- assumption.
      * eapply conv_trans.
        -- eapply conv_subst1. 2: (apply conv_sym ; eassumption). apply conv_refl. assumption.
        -- eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. 1: assumption.
      * apply conv_sym. assumption.
      * assumption.
      * assumption.
      * eapply conv_conv. 1: eassumption. exact hAA.
  - (* first projection *)
    intros Γ i j A B i' j' A' B' m n hm ihm l T0 ht. via_T0 T0.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (sound_ne_retype _ _ _ _ _ _ (ihm _ _ t_Wt) t_Wt) as (hSig & hn & hmn).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (<- & <- & hAA & hBB).
    assert (hA : Γ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
    assert (hB : Γ ,, (i , A) ⊢< lsucc j > B : Sort j) by (eapply validity_conv_left ; eassumption).
    assert (hBB' : Γ ,, (i , A') ⊢< lsucc j > B' ≡ B : Sort j).
    { apply conv_sym. eapply conv_conv_ext. 1: eassumption. assumption. }
    split. 2: split.
    + eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
    + eapply ne_conv.
      * econstructor. 1,2: eassumption.
        eapply ne_conv. 1: eassumption. apply conv_sym. apply conv_sigma'. all: assumption.
      * eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. 1: assumption.
      * apply conv_sym. assumption.
      * assumption.
      * assumption.
  - (* second projection *)
    intros Γ i j A B i' j' A' B' m n hm ihm l T0 ht. via_T0 T0.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (sound_ne_retype _ _ _ _ _ _ (ihm _ _ t_Wt) t_Wt) as (hSig & hn & hmn).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (<- & <- & hAA & hBB).
    assert (hA : Γ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
    assert (hB : Γ ,, (i , A) ⊢< lsucc j > B : Sort j) by (eapply validity_conv_left ; eassumption).
    assert (hBB' : Γ ,, (i , A') ⊢< lsucc j > B' ≡ B : Sort j).
    { apply conv_sym. eapply conv_conv_ext. 1: eassumption. assumption. }
    split. 2: split.
    + eapply conv_trans. 2: (apply conv_sym ; exact conv_ty).
      eapply conv_subst1. 1: exact hBB.
      econstructor. 1: assumption.
      * exact hAA.
      * exact hBB.
      * apply conv_refl. eapply type_conv. 1: exact t_Wt.
        apply conv_sym. apply conv_sigma'. all: assumption.
    + eapply ne_conv.
      * econstructor. 1,2: eassumption.
        eapply ne_conv. 1: eassumption. apply conv_sym. apply conv_sigma'. all: assumption.
      * eapply conv_trans. 2: (apply conv_sym ; exact conv_ty).
        eapply conv_subst1. 1: exact hBB.
        econstructor. 1: assumption.
        -- exact hAA.
        -- exact hBB.
        -- eapply conv_conv. 1: (apply conv_sym ; exact hmn).
           apply conv_sym. apply conv_sigma'. all: assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. 1: assumption.
      * apply conv_sym. assumption.
      * assumption.
      * assumption.
  - (* recursor *)
    intros Γ k P m a b n V v1 v2 hm ihm hP ihP ha iha hb ihb l T0 ht. via_T0 T0.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (sound_ne_retype _ _ _ _ _ _ (ihm _ _ t_Wt) t_Wt) as (_ & hn & hmn).
    destruct (ihP (lsucc k) P_Wt) as (hV' & hPV).
    destruct (iha k a_Wt) as (hv1 & hav1).
    destruct (ihb k b_Wt) as (hv2 & hbv2).
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eassumption).
    split. 2: split.
    + apply conv_sym. assumption.
    + eapply ne_conv.
      * econstructor. 1,2: eassumption.
        -- eapply nf_conv. 1: eassumption.
           eapply conv_subst1. 1: eassumption. apply conv_refl. constructor. assumption.
        -- eapply nf_conv_ctx. 2: (apply ctx_conv_rec ; eassumption).
           eapply nf_conv. 1: eassumption. apply conv_psucc. assumption.
      * eapply conv_trans. 2: (apply conv_sym ; eassumption).
        eapply conv_subst1. 1: (apply conv_sym ; eassumption).
        apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. all: eassumption.
  - (* whnf of the synthesised type *)
    intros Γ m n T C hm ihm hTC l T0 ht.
    destruct (ihm _ _ ht) as (hn & hmn).
    assert (hTC' : Γ ⊢< lsucc l > T ≡ C : Sort l).
    { eapply red_w_nf_conv. 2: eassumption. eapply validity_ty_ty. eapply validity_conv_left. eassumption. }
    split.
    + eapply ne_conv. all: eassumption.
    + eapply conv_conv. all: eassumption.
Qed.

(** Lemma 4.5 *)
Lemma algo_sound Γ l t v T :
  Γ ⊢< l > t : T →
  Γ ⊢ t ↘nf v : T →
  Γ ⊢nf< l > v : T ∧ Γ ⊢< l > t ≡ v : T.
Proof.
  intros ht h. eapply (proj1 algo_sound_gen). all: eassumption.
Qed.

(** ** Determinism of the algorithm (Lemma 4.6) *)

(** Two whnfs of the same term are equal; when they have different
  shapes, or when one of them is a whne and the other is not, this is a
  contradiction. *)
Ltac wcontra :=
  match goal with
  | h1 : ?t ↘w ?a, h2 : ?t ↘w ?b |- _ =>
    let e := fresh "e" in
    pose proof (red_w_nf_det _ _ _ h1 h2) as e ;
    first [
      discriminate e
    | (subst ; match goal with h : _ ⊢ _ ↘ne _ : _ |- _ => solve [ inversion h ] end)
    ]
  end.

Ltac not_ntype :=
  exfalso ; match goal with h : pos_or_whne _ |- _ => inversion h as [ | | ? hsp ] ; inversion hsp end.

(** Lemma 4.6 *)
Lemma algo_det :
  (∀ Γ t v T, Γ ⊢ t ↘nf v : T → ∀ v', Γ ⊢ t ↘nf v' : T → v = v') ∧
  (∀ Γ t v C, Γ ⊢ t ↘nfw v : C → ∀ v', Γ ⊢ t ↘nfw v' : C → v = v') ∧
  (∀ Γ m n T, Γ ⊢ m ↘ne n : T → ∀ n' T', Γ ⊢ m ↘ne n' : T' → n = n' ∧ T = T') ∧
  (∀ Γ m n C, Γ ⊢ m ↘new n : C → ∀ n' C', Γ ⊢ m ↘new n' : C' → n = n' ∧ C = C').
Proof.
  apply algo_mutind.
  - (* whnf of the type *)
    intros Γ t v T C hTC hw ih v' h.
    inversion h as [? ? ? ? C' hTC' hw']. subst.
    pose proof (red_w_nf_det _ _ _ hTC hTC').
    subst. auto.
  - (* Π *)
    intros Γ i j A B t v h ih v' h'.
    inversion h'. 2: not_ntype.
    subst. f_equal. auto.
  - (* unit *)
    intros Γ l t hon v' h'.
    inversion h'. 1: reflexivity.
    not_ntype.
  - (* Σ *)
    intros Γ i j A B t v1 v2 h1 ih1 h2 ih2 v' h'.
    inversion h'. 2: not_ntype.
    subst. f_equal. all: auto.
  - (* zero *)
    intros Γ t hw v' h'.
    inversion h'. all: subst. all: try wcontra.
    reflexivity.
  - (* successor *)
    intros Γ t m v hw h ih v' h'.
    inversion h'. all: subst. all: try wcontra.
    match goal with h1 : t ↘w succ _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hw h1) as e ; injection e as <-
    end.
    f_equal. auto.
  - (* universe *)
    intros Γ l t k hw v' h'.
    inversion h'. all: subst. all: try wcontra.
    match goal with h1 : t ↘w Sort _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hw h1) as e ; injection e as <-
    end.
    reflexivity.
  - (* unit type *)
    intros Γ l t k hon hw v' h'.
    inversion h'. all: subst. all: try wcontra.
    match goal with h1 : t ↘w Unit _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hw h1) as e ; injection e as <-
    end.
    reflexivity.
  - (* natural numbers *)
    intros Γ l t hw v' h'.
    inversion h'. all: subst. all: try wcontra.
    reflexivity.
  - (* Π type *)
    intros Γ l t i j A B vA vB hw hA ihA hB ihB v' h'.
    inversion h'. all: subst. all: try wcontra.
    match goal with h1 : t ↘w Pi _ _ _ _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hw h1) as e ;
      injection e as <- <- <- <-
    end.
    f_equal. all: auto.
  - (* Σ type *)
    intros Γ l t i j A B vA vB hw hA ihA hB ihB v' h'.
    inversion h'. all: subst. all: try wcontra.
    match goal with h1 : t ↘w Sigma _ _ _ _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hw h1) as e ;
      injection e as <- <- <- <-
    end.
    f_equal. all: auto.
  - (* neutral *)
    intros Γ t s n C T hC hts hws hs ih v' h'.
    inversion h'. all: subst. all: try not_ntype. all: try wcontra.
    match goal with h1 : t ↘w ?s', h2 : _ ⊢ ?s' ↘ne _ : _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hts h1) as e ; subst s'
    end.
    eapply ih. eassumption.
  - (* variable *)
    intros Γ x l A hx n' T' h'.
    inversion h'. subst.
    match goal with h : _ ∋< _ > x : _ |- _ => destruct (var_unique _ _ _ _ _ _ hx h) as [_ ->] end.
    auto.
  - (* application *)
    intros Γ i j A B i' j' A' B' m q n v hm ihm hq ihq n' T' h'.
    inversion h'. subst.
    match goal with h : _ ⊢ m ↘new _ : _ |- _ =>
      destruct (ihm _ _ h) as [<- e] ; injection e as <- <- <- <-
    end.
    match goal with h : _ ⊢ q ↘nf _ : _ |- _ => pose proof (ihq _ h) end.
    subst. auto.
  - (* first projection *)
    intros Γ i j A B i' j' A' B' m n hm ihm n' T' h'.
    inversion h'. subst.
    match goal with h : _ ⊢ m ↘new _ : _ |- _ =>
      destruct (ihm _ _ h) as [<- e] ; injection e as <- <- <- <-
    end.
    auto.
  - (* second projection *)
    intros Γ i j A B i' j' A' B' m n hm ihm n' T' h'.
    inversion h'. subst.
    match goal with h : _ ⊢ m ↘new _ : _ |- _ =>
      destruct (ihm _ _ h) as [<- e] ; injection e as <- <- <- <-
    end.
    auto.
  - (* recursor *)
    intros Γ l P m a b n V v1 v2 hm ihm hP ihP ha iha hb ihb n' T' h'.
    inversion h'. subst.
    match goal with h : _ ⊢ m ↘new _ : _ |- _ =>
      destruct (ihm _ _ h) as [<- _]
    end.
    match goal with h : _ ⊢ P ↘nf _ : _ |- _ => pose proof (ihP _ h) end.
    match goal with h : _ ⊢ a ↘nf _ : _ |- _ => pose proof (iha _ h) end.
    match goal with h : _ ⊢ b ↘nf _ : _ |- _ => pose proof (ihb _ h) end.
    subst. auto.
  - (* whnf of the synthesised type *)
    intros Γ m n T C hm ihm hTC n' C' h'.
    inversion h' as [? ? ? T' ? hm' hTC']. subst.
    destruct (ihm _ _ hm') as [<- <-].
    split. 1: reflexivity.
    eapply red_w_nf_det. all: eassumption.
Qed.

(** ** Completeness (Theorem 4.7) *)

Lemma ebody_lam i j A B i' j' A' B' v :
  ebody i j A B (lam i' j' A' B' v) →w v.
Proof.
  unfold ebody. cbn.
  rewrite <- (ren_up_subst_var0 v) at 2.
  constructor.
Qed.

(** The cases of abstractions and pairs: the η-expansion of a term convertible to an
  abstraction is convertible to its body, and the projections of a term convertible to a
  pair are convertible to its components. *)

Lemma ebody_conv_lam Γ i j A B A0 B0 x v :
  Γ ⊢< lmax i j > x ≡ lam i j A0 B0 v : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B x ≡ v : B.
Proof.
  intros hx. pose proof (ebody_conv _ _ _ _ _ _ _ hx) as hb.
  eapply conv_trans. 1: exact hb. eapply red_w_conv.
  - eapply validity_conv_right. exact hb.
  - apply ebody_lam.
Qed.

Lemma pi1_conv_pair Γ i j A B A0 B0 a b x :
  Γ ⊢< lmax i j > x ≡ pair i j A0 B0 a b : Sigma i j A B →
  Γ ⊢< i > pi1 i j A B x ≡ a : A.
Proof.
  intros hx.
  destruct (sigma_ty_inv _ _ _ _ _ _ (validity_ty_ty _ _ _ _ (validity_conv_left _ _ _ _ _ hx)))
    as (_ & hA & hB).
  assert (h : Γ ⊢< i > pi1 i j A B x ≡ pi1 i j A B (pair i j A0 B0 a b) : A).
  { econstructor. 1: exact hA. 1,2: apply conv_refl ; assumption. exact hx. }
  eapply conv_trans. 1: exact h.
  eapply red_w_conv. 2: constructor. eapply validity_conv_right. exact h.
Qed.

Lemma pi2_conv_pair Γ i j A B A0 B0 a b x y :
  Γ ⊢< lmax i j > x ≡ pair i j A0 B0 a b : Sigma i j A B →
  Γ ⊢< lmax i j > y ≡ pair i j A0 B0 a b : Sigma i j A B →
  Γ ⊢< j > pi2 i j A B x ≡ b : B <[ (pi1 i j A B y) .. ].
Proof.
  intros hx hy.
  destruct (sigma_ty_inv _ _ _ _ _ _ (validity_ty_ty _ _ _ _ (validity_conv_left _ _ _ _ _ hx)))
    as (_ & hA & hB).
  assert (h : Γ ⊢< j > pi2 i j A B x ≡ pi2 i j A B (pair i j A0 B0 a b) : B <[ (pi1 i j A B x) .. ]).
  { econstructor. 1: exact hA. 1,2: apply conv_refl ; assumption. exact hx. }
  eapply conv_conv.
  - eapply conv_trans. 1: exact h.
    eapply red_w_conv. 2: constructor. eapply validity_conv_right. exact h.
  - eapply conv_subst1. 1: (apply conv_refl ; exact hB).
    econstructor. 1: exact hA. 1,2: apply conv_refl ; assumption.
    eapply conv_trans. 1: exact hx. apply conv_sym. exact hy.
Qed.

(** The case of neutral terms: a term convertible to a neutral term at a type convertible
  to a positive canonical type or a whne reduces to a whne compared to it. *)
Lemma whne_of_ne Γ l n T T0 t :
  Γ ⊢ne< l > n : T0 →
  Γ ⊢< lsucc l > T ≡ T0 : Sort l →
  pos_or_whne T0 →
  Γ ⊢< l > t ≡ n : T →
  ∃ s, t ↘w s ∧ Γ ⊢ s ∼ne n.
Proof.
  intros hn hT hT0 ht.
  pose proof (ne_whne _ _ _ _ hn) as hsn0.
  destruct (whne_whnf _ _ _ _ _ (pos_or_whne_nonneg _ _ _ _ hT hT0) ht hsn0) as (s & hts & hsn).
  exists s. split. 1: exact hts.
  apply head_cmp_whne_cmp. 2: exact hsn. apply (proj2 (head_cmp_whne _ _ _ hsn)). exact hsn0.
Qed.

(** The type synthesised for a whne is convertible to any of its types (Lemma 4.5). *)
Lemma algo_ne_retype Γ l m n T T0 :
  Γ ⊢ m ↘ne n : T →
  Γ ⊢< l > m : T0 →
  Γ ⊢< lsucc l > T ≡ T0 : Sort l.
Proof.
  intros h hm. refine (proj1 (sound_ne_retype _ _ _ _ _ _ _ hm)).
  eapply (proj1 (proj2 (proj2 algo_sound_gen))). all: eassumption.
Qed.

(** The size of a term, its number of constructors. *)
Fixpoint size (t : term) : nat :=
  match t with
  | var _ | Sort _ | Unit _ | star _ | Nat | zero => 1
  | Pi _ _ A B | Sigma _ _ A B => S (size A + size B)
  | lam _ _ A B t | pi1 _ _ A B t | pi2 _ _ A B t => S (size A + size B + size t)
  | app _ _ A B t u | pair _ _ A B t u => S (size A + size B + size t + size u)
  | succ t => S (size t)
  | rec _ P t a b => S (size P + size t + size a + size b)
  end.

(** Statement (P) of the proof of Theorem 4.7. *)
Definition compl_nf u := ∀ Γ l T t,
  Γ ⊢nf< l > u : T →
  Γ ⊢< l > t ≡ u : T →
  ∃ v, Γ ⊢ t ↘nf v : T ∧ erase v = erase u.

(** Statement (Q) of the proof of Theorem 4.7, assuming (P) for smaller terms. *)
Lemma algo_complete_ne :
  ∀ Γ l n T, Γ ⊢ne< l > n : T →
  (∀ u, size u < size n → compl_nf u) →
  ∀ m, Γ ⊢ m ∼ne n →
  ∃ n'' T', Γ ⊢ m ↘ne n'' : T' ∧ erase n'' = erase n.
Proof.
  induction 1 as [ Γ x l A hΓ hx | Γ i j A0 B0 n1 v1 hA0 hB0 hn1 ihn hv1
    | Γ i j A0 B0 n1 hA0 hB0 hn1 ihn | Γ i j A0 B0 n1 hA0 hB0 hn1 ihn
    | Γ k P0 n1 v1 v2 hP0 hn1 ihn hv1 hv2 | Γ l n T T' hn ihn hTT' ].
  all: intros hsz m hmn.
  - (* variable *)
    inversion hmn. subst.
    eexists _, _. split. 1: (eapply algo_var ; eassumption).
    reflexivity.
  - (* application *)
    inversion hmn as [| ? ? Am Bm m1 q ? ? ? ? cAm cBm cm1 cq | | | ]. subst.
    pose proof (whne_cmp_typing _ _ _ _ _ (ne_typing _ _ _ _ hn1) cm1) as hm1.
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 cm1) as (n1'' & T1 & hm1a & an1'').
    destruct (whnf_pi _ _ _ _ _ _ _ (algo_ne_retype _ _ _ _ _ _ hm1a hm1)) as (A & B & hT1w & hAA & hBB).
    destruct (hsz v1 ltac:(cbn ; lia) Γ i A q) as (v1'' & hqa & av1'').
    { eapply nf_conv. 1: eassumption. apply conv_sym. assumption. }
    { eapply conv_conv. 1: exact cq. eapply conv_trans. 1: exact cAm. apply conv_sym. exact hAA. }
    exists (app i j A B n1'' v1''), (B <[ q .. ]). split.
    + eapply algo_app. 2: eassumption. eapply algo_new_whnf. all: eassumption.
    + cbn. congruence.
  - (* first projection *)
    inversion hmn as [| | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | | ]. subst.
    pose proof (whne_cmp_typing _ _ _ _ _ (ne_typing _ _ _ _ hn1) cm1) as hm1.
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 cm1) as (n1'' & T1 & hm1a & an1'').
    destruct (whnf_sigma _ _ _ _ _ _ _ (algo_ne_retype _ _ _ _ _ _ hm1a hm1)) as (A & B & hT1w & hAA & hBB).
    exists (pi1 i j A B n1''), A. split.
    + eapply algo_pi1. eapply algo_new_whnf. all: eassumption.
    + cbn. congruence.
  - (* second projection *)
    inversion hmn as [| | | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | ]. subst.
    pose proof (whne_cmp_typing _ _ _ _ _ (ne_typing _ _ _ _ hn1) cm1) as hm1.
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 cm1) as (n1'' & T1 & hm1a & an1'').
    destruct (whnf_sigma _ _ _ _ _ _ _ (algo_ne_retype _ _ _ _ _ _ hm1a hm1)) as (A & B & hT1w & hAA & hBB).
    exists (pi2 i j A B n1''), (B <[ (pi1 i j A B m1) .. ]). split.
    + eapply algo_pi2. eapply algo_new_whnf. all: eassumption.
    + cbn. congruence.
  - (* recursor *)
    inversion hmn as [| | | | ? Pm m1 a b ? ? ? ? cPm cm1 cav cbv]. subst.
    pose proof (whne_cmp_typing _ _ _ _ _ (ne_typing _ _ _ _ hn1) cm1) as hm1.
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; exact hm1).
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 cm1) as (n1'' & T1 & hm1a & an1'').
    destruct (hsz P0 ltac:(cbn ; lia) (Γ ,, (lzero , Nat)) (lsucc k) (Sort k) Pm) as (V & hPa & aV).
    1,2: assumption.
    destruct (hsz v1 ltac:(cbn ; lia) Γ k (Pm <[ zero .. ]) a) as (v1'' & ha & av1''). 2: assumption.
    { eapply nf_conv. 1: eassumption.
      eapply conv_subst1. 1: (apply conv_sym ; eassumption). apply conv_refl. constructor. assumption. }
    destruct (hsz v2 ltac:(cbn ; lia) (Γ ,, (lzero , Nat) ,, (k , Pm)) k (Pm <[ psucc ]) b)
      as (v2'' & hb & av2''). 2: assumption.
    { eapply nf_conv_ctx. 2: (apply ctx_conv_rec ; apply conv_sym ; eassumption).
      eapply nf_conv. 1: eassumption. apply conv_psucc. apply conv_sym. assumption. }
    exists (rec k V n1'' v1'' v2''), (Pm <[ m1 .. ]). split.
    + eapply algo_rec. 2-4: eassumption. eapply algo_new_whnf. 1: eassumption.
      eapply whnf_nat. eapply algo_ne_retype. all: eassumption.
    + cbn. congruence.
  - (* conversion *)
    apply ihn. all: assumption.
Qed.

(** Theorem 4.7, that is, statement (P) of its proof, by induction on the size of [u]. *)
Theorem algo_complete Γ l t u T :
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢nf< l > u : T →
  ∃ v, Γ ⊢ t ↘nf v : T ∧ erase v = erase u.
Proof.
  intros ht hu. revert Γ l T t hu ht. change (compl_nf u).
  induction u as [u ih] using (well_founded_ind (well_founded_ltof _ size)).
  unfold ltof in ih.
  intros Γ l T t hu ht.
  pose proof hu as hinv. apply nf_inv in hinv.
  inversion hinv as [ k ? hΓ el hT | i j A0 B0 ? hA0 hB0 el hT | i j A0 B0 ? hA0 hB0 el hT
    | k ? hΓ el hT | ? hΓ el hT | k ? hΓ el hT | ? hΓ el hT | v0 ? hv0 el hT
    | i j A0 B0 v0 ? hA0 hB0 hv0 el hT | i j A0 B0 a b ? hA0 hB0 ha hb el hT | ? T0 ? hn hT0 hT ].
  all: subst.
  - (* universe *)
    exists (Sort k). split. 2: reflexivity.
    econstructor. 1: (eapply whnf_sort ; eassumption).
    constructor. eapply whnf_sort. eapply conv_conv. all: eassumption.
  - (* Π *)
    assert (ht' : Γ ⊢< lsucc (lmax i j) > t ≡ Pi i j A0 B0 : Sort (lmax i j))
      by (eapply conv_conv ; eassumption).
    destruct (whnf_pi _ _ _ _ _ _ _ ht') as (A & B & htw & hAA & hBB).
    destruct (ih A0 ltac:(cbn ; lia) Γ (lsucc i) (Sort i) A) as (vA & hvA & hvAA). 1,2: assumption.
    destruct (ih B0 ltac:(cbn ; lia) (Γ ,, (i , A)) (lsucc j) (Sort j) B) as (vB & hvB & hvBB).
    2: assumption.
    { eapply nf_conv_ctx. 1: eassumption. apply ctx_conv_ext. apply conv_sym. assumption. }
    exists (Pi i j vA vB). split.
    + econstructor. 1: (eapply whnf_sort ; eassumption). econstructor. all: eassumption.
    + cbn. congruence.
  - (* Σ *)
    assert (ht' : Γ ⊢< lsucc (lmax i j) > t ≡ Sigma i j A0 B0 : Sort (lmax i j))
      by (eapply conv_conv ; eassumption).
    destruct (whnf_sigma _ _ _ _ _ _ _ ht') as (A & B & htw & hAA & hBB).
    destruct (ih A0 ltac:(cbn ; lia) Γ (lsucc i) (Sort i) A) as (vA & hvA & hvAA). 1,2: assumption.
    destruct (ih B0 ltac:(cbn ; lia) (Γ ,, (i , A)) (lsucc j) (Sort j) B) as (vB & hvB & hvBB).
    2: assumption.
    { eapply nf_conv_ctx. 1: eassumption. apply ctx_conv_ext. apply conv_sym. assumption. }
    exists (Sigma i j vA vB). split.
    + econstructor. 1: (eapply whnf_sort ; eassumption). econstructor. all: eassumption.
    + cbn. congruence.
  - (* unit type *)
    exists (Unit k). split. 2: reflexivity.
    econstructor. 1: (eapply whnf_sort ; eassumption).
    constructor.
    + eapply unit_on_unit. eapply validity_conv_right. eassumption.
    + eapply whnf_unit. eapply conv_conv. all: eassumption.
  - (* natural numbers *)
    exists Nat. split. 2: reflexivity.
    econstructor. 1: (eapply whnf_sort ; eassumption).
    constructor. eapply whnf_nat. eapply conv_conv. all: eassumption.
  - (* unit *)
    exists (star k). split. 2: reflexivity.
    econstructor. 1: (eapply whnf_unit ; eassumption).
    constructor. eapply unit_on_unit. eapply validity_conv_right. eassumption.
  - (* zero *)
    exists zero. split. 2: reflexivity.
    econstructor. 1: (eapply whnf_nat ; eassumption).
    constructor. eapply zero_whnf. eapply conv_conv. all: eassumption.
  - (* successor *)
    destruct (succ_whnf Γ t v0) as (s1 & hts & hs1). 1: (eapply conv_conv ; eassumption).
    destruct (ih v0 ltac:(cbn ; lia) Γ lzero Nat s1) as (v1' & hv1' & hv1'v0). 1,2: assumption.
    exists (succ v1'). split.
    + econstructor. 1: (eapply whnf_nat ; eassumption). econstructor. all: eassumption.
    + cbn. congruence.
  - (* λ *)
    destruct (whnf_pi Γ (lmax i j) T i j A0 B0) as (A & B & hTw & hAA & hBB). 1: assumption.
    assert (ht' : Γ ⊢< lmax i j > t ≡ lam i j A0 B0 v0 : Pi i j A B).
    { eapply conv_conv. 1: eassumption. eapply red_w_nf_conv. 2: eassumption.
      eapply validity_conv_left. eassumption. }
    destruct (ih v0 ltac:(cbn ; lia) (Γ ,, (i , A)) j B (ebody i j A B t)) as (v & hv & hvv0).
    2: (eapply ebody_conv_lam ; exact ht').
    { eapply nf_conv. 2: (apply conv_sym ; exact hBB).
      eapply nf_conv_ctx. 1: eassumption. apply ctx_conv_ext. apply conv_sym. assumption. }
    exists (lam i j A B v). split.
    + econstructor. 1: eassumption. constructor. exact hv.
    + cbn. congruence.
  - (* pair *)
    destruct (whnf_sigma Γ (lmax i j) T i j A0 B0) as (A & B & hTw & hAA & hBB). 1: assumption.
    assert (hTC : Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j)).
    { eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption. }
    assert (ht' : Γ ⊢< lmax i j > t ≡ pair i j A0 B0 a b : Sigma i j A B) by (eapply conv_conv ; eassumption).
    pose proof (pi1_conv_pair _ _ _ _ _ _ _ _ _ _ ht') as hp1.
    destruct (ih a ltac:(cbn ; lia) Γ i A (pi1 i j A B t)) as (v1 & hv1 & hv1a). 2: assumption.
    { eapply nf_conv. 1: eassumption. apply conv_sym. assumption. }
    destruct (ih b ltac:(cbn ; lia) Γ j (B <[ (pi1 i j A B t) .. ]) (pi2 i j A B t)) as (v2 & hv2 & hv2b).
    2: (eapply pi2_conv_pair ; exact ht').
    { eapply nf_conv. 1: eassumption. apply conv_sym. eapply conv_subst1. all: eassumption. }
    exists (pair i j A B v1 v2). split.
    + econstructor. 1: eassumption. constructor. all: assumption.
    + cbn. congruence.
  - (* neutral *)
    destruct (neutral_type_whnf _ _ _ _ hT hT0) as (C & hTC & hC).
    destruct (whne_of_ne _ _ _ _ _ _ hn hT hT0 ht) as (s & hts & hsn').
    destruct (algo_complete_ne _ _ _ _ hn ih s hsn') as (n'' & T' & hsa & hn'').
    exists n''. split. 2: assumption.
    econstructor. 1: eassumption. eapply algow_ne. 1,2,4: eassumption.
    exact (proj1 (whne_cmp_whne _ _ _ hsn')).
Qed.


(** ** Uniqueness of long normal forms *)

(** Corollary 4.9, direct implication *)
Corollary long_unique Γ l v v' T :
  Γ ⊢nf< l > v : T →
  Γ ⊢nf< l > v' : T →
  Γ ⊢< l > v ≡ v' : T →
  erase v = erase v'.
Proof.
  intros hv hv' h.
  destruct (algo_complete _ _ _ _ _ (conv_refl _ _ _ _ (validity_conv_left _ _ _ _ _ h)) hv)
    as (w & hw & hwv).
  destruct (algo_complete _ _ _ _ _ h hv') as (w' & hw' & hw'v').
  pose proof (proj1 algo_det _ _ _ _ hw _ hw') as e. subst.
  congruence.
Qed.

(** Corollary 4.9 *)
Corollary erasure_conv Γ l v v' T :
  Γ ⊢nf< l > v : T →
  Γ ⊢nf< l > v' : T →
  Γ ⊢< l > v ≡ v' : T ↔ erase v = erase v'.
Proof.
  intros hv hv'. split.
  - intros h. eapply long_unique. all: eassumption.
  - intros e. eapply erase_nf. all: eassumption.
Qed.

(** ** Corollaries *)

(** Normalisation by the algorithm of a reduction-free normalisable term, used in the
  proof of Corollary 4.10. *)
Corollary algo_total Γ l t T :
    rfn Γ l t T →
    ∃ v,
      Γ ⊢ t ↘nf v : T ∧
      (∀ v', Γ ⊢ t ↘nf v' : T → v' = v) ∧
      Γ ⊢nf< l > v : T ∧ Γ ⊢< l > t ≡ v : T.
Proof.
  intros (u & hu & htu).
  pose proof (validity_conv_left _ _ _ _ _ htu) as ht.
  destruct (algo_complete _ _ _ _ _ htu hu) as (v & hv & hvu).
  destruct (algo_sound _ _ _ _ _ ht hv) as (hvnf & htv).
  exists v. split. 2: split. 3: split.
  - assumption.
  - intros v' hv'. symmetry. eapply (proj1 algo_det). all: eassumption.
  - assumption.
  - assumption.
Qed.

(** Corollary 4.10 *)
Corollary decide_conversion Γ l t t' T :
    rfn Γ l t T →
    rfn Γ l t' T →
    ∃ v v',
      Γ ⊢ t ↘nf v : T ∧ (∀ w, Γ ⊢ t ↘nf w : T → w = v) ∧
      Γ ⊢ t' ↘nf v' : T ∧ (∀ w, Γ ⊢ t' ↘nf w : T → w = v') ∧
      (Γ ⊢< l > t ≡ t' : T ↔ erase v = erase v').
Proof.
  intros ht ht'.
  destruct (algo_total _ _ _ _ ht) as (v & hv & huv & hvnf & htv).
  destruct (algo_total _ _ _ _ ht') as (v' & hv' & huv' & hvnf' & htv').
  exists v, v'. repeat split. 1-4: assumption.
  - intros h. apply (proj1 (erasure_conv _ _ _ _ _ hvnf hvnf')).
    eapply conv_trans. 1: (apply conv_sym ; eassumption).
    eapply conv_trans. 1: eassumption. assumption.
  - intros e. eapply conv_trans. 1: eassumption.
    eapply conv_trans. 1: exact (proj2 (erasure_conv _ _ _ _ _ hvnf hvnf') e).
    apply conv_sym. assumption.
Qed.

End Algorithm.

End Make.
