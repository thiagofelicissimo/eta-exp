(** * Transporting reductions along annotation irrelevance (Section 10) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require Confluence.

Module Make (Import L : Levels).

Include Confluence.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Rules of annotation irrelevance at convertible terms

  The rules of [≈] can be applied to terms whose immediate subterms are convertible to
  the ones of a reference term, with the subterms related at the premises of the
  reference term. *)

Lemma ai_pi_at Γ i j A A1 A3 B1 B3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ⊢< lsucc i > A1 ≈ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ≈ B3 : Sort j →
  Γ ⊢< lsucc (lmax i j) > Pi i j A1 B1 ≈ Pi i j A3 B3 : Sort (lmax i j).
Proof.
  intros hA hA1 hB1. constructor. 1: assumption.
  eapply annirr_conv_ty_in_ctx. all: eassumption.
Qed.

Lemma ai_sigma_at Γ i j A A1 A3 B1 B3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ⊢< lsucc i > A1 ≈ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ≈ B3 : Sort j →
  Γ ⊢< lsucc (lmax i j) > Sigma i j A1 B1 ≈ Sigma i j A3 B3 : Sort (lmax i j).
Proof.
  intros hA hA1 hB1. constructor. 1: assumption.
  eapply annirr_conv_ty_in_ctx. all: eassumption.
Qed.

Lemma ai_lam_at Γ i j A B A1 B1 s1 A3 B3 s3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lsucc i > A ≡ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B3 : Sort j →
  Γ ,, (i , A) ⊢< j > s1 ≈ s3 : B →
  Γ ⊢< lmax i j > lam i j A1 B1 s1 ≈ lam i j A3 B3 s3 : Pi i j A B.
Proof.
  intros hA1 hB1 hA3 hB3 hs.
  eapply annirr_conv_ty_sym. 2: (apply conv_pi' ; [ exact hA1 | exact hB1 ]).
  constructor.
  - eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
  - eapply conv_conv_ext. 2: eassumption.
    eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
  - eapply annirr_conv_ty_in_ctx. 2: eassumption.
    eapply annirr_conv_ty. all: eassumption.
Qed.

Lemma ai_app_at Γ i j A B u A1 B1 s1 v1 A3 B3 s3 v3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lsucc i > A ≡ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B3 : Sort j →
  Γ ⊢< i > u ≡ v1 : A →
  Γ ⊢< lmax i j > s1 ≈ s3 : Pi i j A B →
  Γ ⊢< i > v1 ≈ v3 : A →
  Γ ⊢< j > app i j A1 B1 s1 v1 ≈ app i j A3 B3 s3 v3 : B <[ u .. ].
Proof.
  intros hA1 hB1 hA3 hB3 hu hs hv.
  eapply annirr_conv_ty_sym. 2: (eapply conv_subst1 ; [ exact hB1 | exact hu ]).
  constructor.
  - eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
  - eapply conv_conv_ext. 2: eassumption.
    eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
  - eapply annirr_conv_ty. 1: eassumption. apply conv_pi'. all: assumption.
  - eapply annirr_conv_ty. all: eassumption.
Qed.

Lemma ai_pair_at Γ i j A B a A1 B1 a1 b1 A3 B3 a3 b3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lsucc i > A ≡ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B3 : Sort j →
  Γ ⊢< i > a ≡ a1 : A →
  Γ ⊢< i > a1 ≈ a3 : A →
  Γ ⊢< j > b1 ≈ b3 : B <[ a .. ] →
  Γ ⊢< lmax i j > pair i j A1 B1 a1 b1 ≈ pair i j A3 B3 a3 b3 : Sigma i j A B.
Proof.
  intros hA1 hB1 hA3 hB3 ha ha' hb.
  eapply annirr_conv_ty_sym. 2: (apply conv_sigma' ; [ exact hA1 | exact hB1 ]).
  constructor.
  - eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
  - eapply conv_conv_ext. 2: eassumption.
    eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
  - eapply annirr_conv_ty. all: eassumption.
  - eapply annirr_conv_ty. 1: eassumption. eapply conv_subst1. all: eassumption.
Qed.

Lemma ai_pi1_at Γ i j A B A1 B1 s1 A3 B3 s3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lsucc i > A ≡ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B3 : Sort j →
  Γ ⊢< lmax i j > s1 ≈ s3 : Sigma i j A B →
  Γ ⊢< i > pi1 i j A1 B1 s1 ≈ pi1 i j A3 B3 s3 : A.
Proof.
  intros hA1 hB1 hA3 hB3 hs.
  eapply annirr_conv_ty_sym. 2: exact hA1.
  constructor.
  - eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
  - eapply conv_conv_ext. 2: eassumption.
    eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
  - eapply annirr_conv_ty. 1: eassumption. apply conv_sigma'. all: assumption.
Qed.

Lemma ai_pi2_at Γ i j A B t A1 B1 s1 A3 B3 s3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lsucc i > A ≡ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B3 : Sort j →
  Γ ⊢< lmax i j > t ≡ s1 : Sigma i j A B →
  Γ ⊢< lmax i j > s1 ≈ s3 : Sigma i j A B →
  Γ ⊢< j > pi2 i j A1 B1 s1 ≈ pi2 i j A3 B3 s3 : B <[ (pi1 i j A B t) .. ].
Proof.
  intros hA1 hB1 hA3 hB3 ht hs.
  assert (hp : Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A1 B1 s1 : A).
  { econstructor. all: eauto using validity_conv_left. }
  eapply annirr_conv_ty_sym. 2: (eapply conv_subst1 ; [ exact hB1 | exact hp ]).
  constructor.
  - eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
  - eapply conv_conv_ext. 2: eassumption.
    eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
  - eapply annirr_conv_ty. 1: eassumption. apply conv_sigma'. all: assumption.
Qed.

Lemma ai_rec_at Γ l P n P1 n1 a1 b1 P3 n3 a3 b3 :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P1 : Sort l →
  Γ ⊢< lzero > n ≡ n1 : Nat →
  Γ ,, (lzero , Nat) ⊢< lsucc l > P1 ≈ P3 : Sort l →
  Γ ⊢< lzero > n1 ≈ n3 : Nat →
  Γ ⊢< l > a1 ≈ a3 : P <[ zero .. ] →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b1 ≈ b3 : P <[ psucc ] →
  Γ ⊢< l > rec l P1 n1 a1 b1 ≈ rec l P3 n3 a3 b3 : P <[ n .. ].
Proof.
  intros hP hn hP1 hn1 ha hb.
  eapply annirr_conv_ty_sym. 2: (eapply conv_subst1 ; [ exact hP | exact hn ]).
  constructor.
  - assumption.
  - assumption.
  - eapply annirr_conv_ty. 1: eassumption.
    eapply conv_subst1. 1: eassumption.
    apply conv_refl. constructor. eauto using validity_conv_ctx, ctx_nat_inv.
  - eapply annirr_conv_ty_in_ctx. 2: eassumption.
    eapply annirr_conv_ty. 1: eassumption. apply conv_psucc. assumption.
Qed.

(** ** Simulation of [⇛η] (Proposition 10.1) *)

Proposition peta_simulation Γ l t t' u T :
  Γ ⊢< l > t ⇛η t' : T →
  Γ ⊢< l > t ≈ u : T →
  ∃ u', Γ ⊢< l > u ⇛η u' : T ∧ Γ ⊢< l > t' ≈ u' : T.
Proof.
  intros h. induction h in u |- * ; intros hu.
  all: try solve [
    pose proof (ai_atom_inv _ _ _ _ _ hu) as e ; cbn in e ; subst ;
    eexists ; split ; [ apply peta_refl ; eapply annirr_typing_r ; eassumption | assumption ] ].
  - (* Π *)
    destruct (ai_pi_inv _ _ _ _ _ _ _ _ hu) as (A2 & B2 & -> & hA & hB & _ & _).
    destruct (IHh1 _ hA) as (A3 & hA3 & hA13).
    destruct (IHh2 _ hB) as (B3 & hB3 & hB13).
    eexists. split.
    + eapply peta_pi_at. 2,3: eassumption. apply annirr_conv. assumption.
    + eapply ai_pi_at. 2,3: eassumption. apply peta_conv_sound. assumption.
  - (* λ *)
    destruct (ai_lam_inv _ _ _ _ _ _ _ _ _ hu) as (A2 & B2 & s2 & -> & hA & hB & hs & _ & _).
    destruct (IHh3 _ hs) as (s3 & hs3 & hs13).
    eexists. split.
    + eapply peta_lam_at. 1,2,5: eassumption.
      * apply peta_refl. eauto using validity_conv_right.
      * apply peta_refl. eauto using validity_conv_right.
    + eapply ai_lam_at. 3-5: eassumption.
      all: apply peta_conv_sound ; assumption.
  - (* application *)
    destruct (ai_app_inv _ _ _ _ _ _ _ _ _ _ hu) as (A2 & B2 & s2 & v2 & -> & hA & hB & hs & hv & _ & _).
    destruct (IHh3 _ hs) as (s3 & hs3 & hs13).
    destruct (IHh4 _ hv) as (v3 & hv3 & hv13).
    eexists. split.
    + eapply peta_app_at. 1,2,6,7: eassumption.
      * apply annirr_conv. assumption.
      * apply peta_refl. eauto using validity_conv_right.
      * apply peta_refl. eauto using validity_conv_right.
    + eapply ai_app_at. 3,4,6,7: eassumption.
      all: apply peta_conv_sound ; assumption.
  - (* Σ *)
    destruct (ai_sigma_inv _ _ _ _ _ _ _ _ hu) as (A2 & B2 & -> & hA & hB & _ & _).
    destruct (IHh1 _ hA) as (A3 & hA3 & hA13).
    destruct (IHh2 _ hB) as (B3 & hB3 & hB13).
    eexists. split.
    + eapply peta_sigma_at. 2,3: eassumption. apply annirr_conv. assumption.
    + eapply ai_sigma_at. 2,3: eassumption. apply peta_conv_sound. assumption.
  - (* pair *)
    destruct (ai_pair_inv _ _ _ _ _ _ _ _ _ _ hu) as (A2 & B2 & a2 & b2 & -> & hA & hB & ha & hb & _ & _).
    destruct (IHh3 _ ha) as (a3 & ha3 & ha13).
    destruct (IHh4 _ hb) as (b3 & hb3 & hb13).
    eexists. split.
    + eapply peta_pair_at. 1,2,6,7: eassumption.
      * apply annirr_conv. assumption.
      * apply peta_refl. eauto using validity_conv_right.
      * apply peta_refl. eauto using validity_conv_right.
    + eapply ai_pair_at. 3,4,6,7: eassumption.
      all: apply peta_conv_sound ; assumption.
  - (* first projection *)
    destruct (ai_pi1_inv _ _ _ _ _ _ _ _ _ hu) as (A2 & B2 & s2 & -> & hA & hB & hs & _ & _).
    destruct (IHh3 _ hs) as (s3 & hs3 & hs13).
    eexists. split.
    + eapply peta_pi1_at. 1,2,5: eassumption.
      * apply peta_refl. eauto using validity_conv_right.
      * apply peta_refl. eauto using validity_conv_right.
    + eapply ai_pi1_at. 3-5: eassumption.
      all: apply peta_conv_sound ; assumption.
  - (* second projection *)
    destruct (ai_pi2_inv _ _ _ _ _ _ _ _ _ hu) as (A2 & B2 & s2 & -> & hA & hB & hs & _ & _).
    destruct (IHh3 _ hs) as (s3 & hs3 & hs13).
    eexists. split.
    + eapply peta_pi2_at. 1,2,6: eassumption.
      * apply annirr_conv. assumption.
      * apply peta_refl. eauto using validity_conv_right.
      * apply peta_refl. eauto using validity_conv_right.
    + eapply ai_pi2_at. 3,4,6: eassumption.
      all: apply peta_conv_sound ; assumption.
  - (* successor *)
    destruct (ai_succ_inv _ _ _ _ _ hu) as (s2 & -> & hs & _ & _).
    destruct (IHh _ hs) as (s3 & hs3 & hs13).
    eexists. split. all: constructor ; eassumption.
  - (* recursor *)
    destruct (ai_rec_inv _ _ _ _ _ _ _ _ _ hu) as (P2 & n2 & a2 & b2 & -> & hP & hn & ha & hb & _ & _).
    destruct (IHh1 _ hP) as (P3 & hP3 & hP13).
    destruct (IHh2 _ hn) as (n3 & hn3 & hn13).
    destruct (IHh3 _ ha) as (a3 & ha3 & ha13).
    destruct (IHh4 _ hb) as (b3 & hb3 & hb13).
    eexists. split.
    + eapply peta_rec_at. 3-6: eassumption.
      all: apply annirr_conv ; assumption.
    + eapply ai_rec_at. 3-6: eassumption.
      all: apply peta_conv_sound ; assumption.
  - (* expansion *)
    destruct (IHh _ hu) as (u0 & hu0 & hu0').
    exists (eta_exp h u0). split.
    + econstructor. all: eassumption.
    + apply annirr_eta. all: assumption.
  - (* conversion *)
    destruct (IHh u) as (u' & hu' & hu'').
    { eapply annirr_conv_ty_sym. all: eassumption. }
    exists u'. split.
    + eapply peta_conv_ty. all: eassumption.
    + eapply annirr_conv_ty. all: eassumption.
Qed.

(** ** Simulation of [⇛β] (Lemma 10.2) *)

Lemma AISubst_id Γ :
  ⊢ Γ →
  Γ ⊢s var ≈ var : Γ.
Proof.
  intros h. apply AISubst_id_conv. apply ctx_conv_refl. assumption.
Qed.

Lemma AISubst_one Γ l A u u' :
  Γ ⊢< l > u ≈ u' : A →
  Γ ⊢s u .. ≈ u' .. : Γ ,, (l , A).
Proof.
  intros h. apply ai_scons_alt.
  - apply AISubst_id. eauto using annirr_ctx.
  - rasimpl. assumption.
Qed.

Lemma AISubst_two Γ l P n n' r r' :
  Γ ⊢< lzero > n ≈ n' : Nat →
  Γ ⊢< l > r ≈ r' : P <[ n .. ] →
  Γ ⊢s (r .: n ..) ≈ (r' .: n' ..) : Γ ,, (lzero , Nat) ,, (l , P).
Proof.
  intros hn hr. apply ai_scons_alt.
  - apply AISubst_one. assumption.
  - rasimpl. assumption.
Qed.

Section SimulationBeta.

Context `{HI : Injectivity}.

Lemma pred_beta_conv_at Γ l t t' T :
  Γ ⊢< l > t ≈ t : T →
  t ⇛β t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros h ht. eapply pred_beta_conv. 2: eassumption. eapply annirr_typing_l. eassumption.
Qed.

(** Lemma 10.2, with the roles of t and u swapped *)
Lemma annirr_pbeta_r Γ l t u u' T :
  Γ ⊢< l > t ≈ u : T →
  u ⇛β u' →
  ∃ t', t ⇛β t' ∧ Γ ⊢< l > t' ≈ u' : T.
Proof.
  intros h hu. induction hu in Γ, l, T, t, h |- *.
  all: apply annirr_sym in h.
  all: try solve [
    pose proof (ai_atom_inv _ _ _ _ _ h) as e ; cbn in e ; subst ;
    eexists ; split ; [ apply pred_beta_refl | apply annirr_sym ; assumption ] ].
  - (* Π *)
    destruct (ai_pi_inv _ _ _ _ _ _ _ _ h) as (A2 & B2 & -> & hA & hB & -> & hT).
    destruct (IHhu1 _ _ _ _ (annirr_sym _ _ _ _ _ hA)) as (A3 & hA3 & hA3').
    destruct (IHhu2 _ _ _ _ (annirr_sym _ _ _ _ _ hB)) as (B3 & hB3 & hB3').
    eexists. split. 1: constructor ; eassumption.
    eapply annirr_conv_ty_sym. 2: eassumption.
    eapply ai_pi_at. 2,3: eassumption.
    eapply conv_trans. 1: (apply annirr_conv ; eassumption).
    eapply pred_beta_conv. 2: eassumption. eauto using annirr_typing_r.
  - (* λ *)
    destruct (ai_lam_inv _ _ _ _ _ _ _ _ _ h) as (A2 & B2 & s2 & -> & hA & hB & hs & -> & hT).
    destruct (IHhu3 _ _ _ _ (annirr_sym _ _ _ _ _ hs)) as (s3 & hs3 & hs3').
    eexists. split. 1: constructor ; [ apply pred_beta_refl | apply pred_beta_refl | eassumption ].
    eapply annirr_conv_ty_sym. 2: eassumption.
    eapply ai_lam_at. 1,2,5: eassumption.
    all: eapply pred_beta_conv ; [ eauto using validity_conv_left | eassumption ].
  - (* application *)
    destruct (ai_app_inv _ _ _ _ _ _ _ _ _ _ h) as (A2 & B2 & s2 & v2 & -> & hA & hB & hs & hv & -> & hT).
    destruct (IHhu3 _ _ _ _ (annirr_sym _ _ _ _ _ hs)) as (s3 & hs3 & hs3').
    destruct (IHhu4 _ _ _ _ (annirr_sym _ _ _ _ _ hv)) as (v3 & hv3 & hv3').
    eexists. split.
    1: constructor ; [ apply pred_beta_refl | apply pred_beta_refl | eassumption | eassumption ].
    eapply annirr_conv_ty_sym. 2: eassumption.
    eapply ai_app_at. 1,2,6,7: eassumption.
    3: eapply conv_trans ; [ apply annirr_conv ; eassumption | ].
    all: eapply pred_beta_conv ; [ eauto using validity_conv_left, annirr_typing_r | eassumption ].
  - (* Σ *)
    destruct (ai_sigma_inv _ _ _ _ _ _ _ _ h) as (A2 & B2 & -> & hA & hB & -> & hT).
    destruct (IHhu1 _ _ _ _ (annirr_sym _ _ _ _ _ hA)) as (A3 & hA3 & hA3').
    destruct (IHhu2 _ _ _ _ (annirr_sym _ _ _ _ _ hB)) as (B3 & hB3 & hB3').
    eexists. split. 1: constructor ; eassumption.
    eapply annirr_conv_ty_sym. 2: eassumption.
    eapply ai_sigma_at. 2,3: eassumption.
    eapply conv_trans. 1: (apply annirr_conv ; eassumption).
    eapply pred_beta_conv. 2: eassumption. eauto using annirr_typing_r.
  - (* pair *)
    destruct (ai_pair_inv _ _ _ _ _ _ _ _ _ _ h) as (A2 & B2 & a2 & b2 & -> & hA & hB & ha & hb & -> & hT).
    destruct (IHhu3 _ _ _ _ (annirr_sym _ _ _ _ _ ha)) as (a3 & ha3 & ha3').
    destruct (IHhu4 _ _ _ _ (annirr_sym _ _ _ _ _ hb)) as (b3 & hb3 & hb3').
    eexists. split.
    1: constructor ; [ apply pred_beta_refl | apply pred_beta_refl | eassumption | eassumption ].
    eapply annirr_conv_ty_sym. 2: eassumption.
    eapply ai_pair_at. 1,2,6,7: eassumption.
    3: eapply conv_trans ; [ apply annirr_conv ; eassumption | ].
    all: eapply pred_beta_conv ; [ eauto using validity_conv_left, annirr_typing_r | eassumption ].
  - (* first projection *)
    destruct (ai_pi1_inv _ _ _ _ _ _ _ _ _ h) as (A2 & B2 & s2 & -> & hA & hB & hs & -> & hT).
    destruct (IHhu3 _ _ _ _ (annirr_sym _ _ _ _ _ hs)) as (s3 & hs3 & hs3').
    eexists. split. 1: constructor ; [ apply pred_beta_refl | apply pred_beta_refl | eassumption ].
    eapply annirr_conv_ty_sym. 2: eassumption.
    eapply ai_pi1_at. 1,2,5: eassumption.
    all: eapply pred_beta_conv ; [ eauto using validity_conv_left | eassumption ].
  - (* second projection *)
    destruct (ai_pi2_inv _ _ _ _ _ _ _ _ _ h) as (A2 & B2 & s2 & -> & hA & hB & hs & -> & hT).
    destruct (IHhu3 _ _ _ _ (annirr_sym _ _ _ _ _ hs)) as (s3 & hs3 & hs3').
    eexists. split. 1: constructor ; [ apply pred_beta_refl | apply pred_beta_refl | eassumption ].
    eapply annirr_conv_ty_sym. 2: eassumption.
    eapply ai_pi2_at. 1,2,6: eassumption.
    3: eapply conv_trans ; [ apply annirr_conv ; eassumption | ].
    all: eapply pred_beta_conv ; [ eauto using validity_conv_left, annirr_typing_r | eassumption ].
  - (* successor *)
    destruct (ai_succ_inv _ _ _ _ _ h) as (s2 & -> & hs & -> & hT).
    destruct (IHhu _ _ _ _ (annirr_sym _ _ _ _ _ hs)) as (s3 & hs3 & hs3').
    eexists. split. 1: constructor ; eassumption.
    eapply annirr_conv_ty_sym. 2: eassumption.
    constructor. assumption.
  - (* recursor *)
    destruct (ai_rec_inv _ _ _ _ _ _ _ _ _ h) as (P2 & n2 & a2 & b2 & -> & hP & hn & ha & hb & -> & hT).
    destruct (IHhu1 _ _ _ _ (annirr_sym _ _ _ _ _ hP)) as (P3 & hP3 & hP3').
    destruct (IHhu2 _ _ _ _ (annirr_sym _ _ _ _ _ hn)) as (n3 & hn3 & hn3').
    destruct (IHhu3 _ _ _ _ (annirr_sym _ _ _ _ _ ha)) as (a3 & ha3 & ha3').
    destruct (IHhu4 _ _ _ _ (annirr_sym _ _ _ _ _ hb)) as (b3 & hb3 & hb3').
    eexists. split. 1: constructor ; eassumption.
    eapply annirr_conv_ty_sym. 2: eassumption.
    eapply ai_rec_at. 3-6: eassumption.
    all: eapply conv_trans ; [ apply annirr_conv ; eassumption | ].
    all: eapply pred_beta_conv ; [ eauto using annirr_typing_r | eassumption ].
  - (* functional β *)
    destruct (ai_app_inv _ _ _ _ _ _ _ _ _ _ h) as (A2 & B2 & v2 & q2 & -> & hA & hB & hv & hq & -> & hT).
    destruct (ai_lam_inv _ _ _ _ _ _ _ _ _ hv) as (A3 & B3 & p2 & -> & hA3 & hB3 & hp & _ & hPi).
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPi) as (<- & <- & hAA & hBB).
    destruct (IHhu1 _ _ _ _ (annirr_sym _ _ _ _ _ hp)) as (p3 & hp3 & hp3').
    destruct (IHhu2 _ _ _ _ (annirr_sym _ _ _ _ _ hq)) as (q3 & hq3 & hq3').
    exists (p3 <[ q3 .. ]). split. 1: constructor ; assumption.
    eapply annirr_conv_ty_sym. 2: eassumption.
    assert (hq' : Γ ⊢< i > q3 ≡ u : A).
    { eapply conv_trans. 1: (apply annirr_conv ; eassumption).
      apply conv_sym. eapply pred_beta_conv. 2: eassumption. eauto using annirr_typing_l. }
    eapply annirr_conv_ty.
    + eapply annirr_subst. 1: eassumption.
      * eauto using annirr_ctx.
      * apply AISubst_one. eapply annirr_conv_ty. 1: eassumption. assumption.
    + cbn. eapply conv_subst1. 1: (apply conv_sym ; eassumption). assumption.
  - (* first projection β *)
    destruct (ai_pi1_inv _ _ _ _ _ _ _ _ _ h) as (A2 & B2 & v2 & -> & hA & hB & hv & -> & hT).
    destruct (ai_pair_inv _ _ _ _ _ _ _ _ _ _ hv) as (A3 & B3 & a2 & b2 & -> & hA3 & hB3 & ha & hb & _ & hSig).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (<- & <- & hAA & hBB).
    destruct (IHhu _ _ _ _ (annirr_sym _ _ _ _ _ ha)) as (a3 & ha3 & ha3').
    exists a3. split. 1: constructor ; assumption.
    eapply annirr_conv_ty_sym. 2: eassumption.
    eapply annirr_conv_ty. 1: eassumption. apply conv_sym. assumption.
  - (* second projection β *)
    pose proof (annirr_typing_l _ _ _ _ _ h) as hu0.
    destruct (pi2_pair_typing _ _ _ _ _ _ _ _ _ _ _ _ _ hu0) as (-> & _ & hT2 & _).
    destruct (ai_pi2_inv _ _ _ _ _ _ _ _ _ h) as (A2 & B2 & v2 & -> & hA & hB & hv & _ & hT).
    destruct (ai_pair_inv _ _ _ _ _ _ _ _ _ _ hv) as (A3 & B3 & a2 & b2 & -> & hA3 & hB3 & ha & hb & _ & hSig).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (<- & <- & hAA & hBB).
    destruct (IHhu _ _ _ _ (annirr_sym _ _ _ _ _ hb)) as (b3 & hb3 & hb3').
    exists b3. split. 1: constructor ; assumption.
    eapply annirr_conv_ty_sym. 2: exact hT2.
    eapply annirr_conv_ty. 1: eassumption.
    apply conv_sym. eapply conv_subst1. 1: eassumption.
    apply conv_refl. eapply type_conv. 1: (eapply annirr_typing_l ; exact ha).
    apply conv_sym. assumption.
  - (* first recursor β *)
    destruct (ai_rec_inv _ _ _ _ _ _ _ _ _ h) as (P2 & n2 & a2 & b2 & -> & hP & hn & ha & hb & -> & hT).
    pose proof (ai_atom_inv _ _ _ _ _ hn) as e. cbn in e. subst.
    destruct (IHhu _ _ _ _ (annirr_sym _ _ _ _ _ ha)) as (a3 & ha3 & ha3').
    exists a3. split. 1: constructor ; assumption.
    eapply annirr_conv_ty_sym. all: eassumption.
  - (* second recursor β *)
    destruct (ai_rec_inv _ _ _ _ _ _ _ _ _ h) as (P2 & n2 & a2 & b2 & -> & hP & hn & ha & hb & -> & hT).
    destruct (ai_succ_inv _ _ _ _ _ hn) as (m2 & -> & hm & _ & _).
    destruct (IHhu1 _ _ _ _ (annirr_sym _ _ _ _ _ hP)) as (P3 & hP3 & hP3').
    destruct (IHhu2 _ _ _ _ (annirr_sym _ _ _ _ _ hm)) as (m3 & hm3 & hm3').
    destruct (IHhu3 _ _ _ _ (annirr_sym _ _ _ _ _ ha)) as (a3 & ha3 & ha3').
    destruct (IHhu4 _ _ _ _ (annirr_sym _ _ _ _ _ hb)) as (b3 & hb3 & hb3').
    assert (hPc : Γ ,, (lzero , Nat) ⊢< lsucc l0 > P ≡ P3 : Sort l0).
    { eapply conv_trans. 1: (apply annirr_conv ; eassumption).
      eapply pred_beta_conv. 2: eassumption. eauto using annirr_typing_r. }
    assert (hmc : Γ ⊢< lzero > t0 ≡ m3 : Nat).
    { eapply conv_trans. 1: (apply annirr_conv ; eassumption).
      eapply pred_beta_conv. 2: eassumption. eauto using annirr_typing_r. }
    assert (hrec : Γ ⊢< l0 > rec l0 P3 m3 a3 b3 ≈ rec l0 P' t' a' b' : P <[ t0 .. ]).
    { eapply ai_rec_at. all: eassumption. }
    exists (b3 <[ (rec l0 P3 m3 a3 b3) .: m3 .. ]). split. 1: constructor ; assumption.
    eapply annirr_conv_ty_sym. 2: eassumption.
    eapply annirr_conv_ty.
    + eapply annirr_subst. 1: eassumption.
      * eauto using annirr_ctx.
      * eapply AISubst_two. 1: eassumption.
        eapply annirr_conv_ty. 1: eassumption.
        eapply conv_sort_refl_subst1. 2: eassumption. eauto using validity_conv_left.
    + unfold psucc. asimpl. eapply conv_sort_refl_subst1.
      * eauto using validity_conv_left.
      * constructor. apply conv_sym. assumption.
Qed.

(** Lemma 10.2 *)
Lemma annirr_pbeta Γ l t t' u T :
  t ⇛β t' →
  Γ ⊢< l > t ≈ u : T →
  ∃ u', u ⇛β u' ∧ Γ ⊢< l > t' ≈ u' : T.
Proof.
  intros ht h. apply annirr_sym in h.
  destruct (annirr_pbeta_r _ _ _ _ _ _ h ht) as (u' & hu' & h').
  exists u'. split. 1: assumption. apply annirr_sym. assumption.
Qed.

End SimulationBeta.

End Make.
