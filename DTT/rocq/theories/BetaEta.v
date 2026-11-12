(** * βη-reduction and conversion (Section 4.5: Definition 4.11 and Lemma 4.12) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require Congruence.

Module Make (Import L : Levels).

Include Congruence.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** βη-reduction (Definition 4.11)

  A β-step is a parallel β-reduction between convertible terms of type [T], and an
  η-step is a parallel η-expansion. *)

Definition tpbeta Γ l t u T : Prop :=
  Γ ⊢< l > t ≡ u : T ∧ t ⇛β u.

Notation "Γ ⊢< l > t ⇛β u : T" := (tpbeta Γ l t u T)
  (at level 50, l, t, u, T at next level).

Definition pred_be : trel :=
  λ Γ l t u T, Γ ⊢< l > t ⇛β u : T ∨ Γ ⊢< l > t ⇛η u : T.

Notation "Γ ⊢< l > t ⇛βη u : T" := (pred_be Γ l t u T)
  (at level 50, l, t, u, T at next level).

Notation "Γ ⊢< l > t ⇛βη* u : T" := (rtc pred_be Γ l T t u)
  (at level 50, l, t, u, T at next level).

(** The reflexive-symmetric-transitive closure, at fixed context, level and type. *)
Definition convr Γ l T : relation term := rstc pred_be Γ l T.

(** Basic properties of [⇛βη] *)

Lemma pred_be_sound Γ l t u T :
  Γ ⊢< l > t ⇛βη u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros [[h _] | h].
  - assumption.
  - apply peta_conv_sound. assumption.
Qed.

Lemma pred_be_conv Γ l t u A B :
  Γ ⊢< l > t ⇛βη u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t ⇛βη u : B.
Proof.
  intros [[ht h] | h] hAB.
  - left. split. 2: assumption. eapply conv_conv. all: eassumption.
  - right. eapply peta_conv. all: eassumption.
Qed.

Lemma pred_be_ctx Γ Δ l t u T :
  Γ ⊢< l > t ⇛βη u : T →
  ⊢ Γ ≡ Δ →
  Δ ⊢< l > t ⇛βη u : T.
Proof.
  intros [[ht h] | h] hc.
  - left. split. 2: assumption. eapply conv_in_ctx_conv. all: eassumption.
  - right. eapply peta_conv_ctx. all: eassumption.
Qed.

(** The congruence rules of [⇛βη], in the form of [Congruence.v]. *)
Ltac red_be_cong :=
  intros ;
  match goal with
  | h : pred_be _ _ _ _ _ |- _ =>
    destruct h as [[? ?] | ?] ; [
      left ; split ; [ econstructor ; eauto using conv_refl, validity_conv_left | constructor ; first [ assumption | apply pred_beta_refl ] ]
    | right ; econstructor ; first [ eassumption | apply peta_refl ; eassumption ] ]
  end.

Ltac be_rtc_cong lem :=
  eapply lem ;
  [ apply pred_be_sound | apply pred_be_conv | apply pred_be_ctx | .. ] ;
  try solve [ red_be_cong ].

Lemma rtc_be_ctx Γ Δ l T t u :
  Γ ⊢< l > t ⇛βη* u : T →
  ⊢ Γ ≡ Δ →
  Δ ⊢< l > t ⇛βη* u : T.
Proof.
  intros. be_rtc_cong rtc_ctx. all: eassumption.
Qed.

Lemma rtc_be_conv Γ l A B t u :
  Γ ⊢< l > t ⇛βη* u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t ⇛βη* u : B.
Proof.
  intros. be_rtc_cong rtc_conv. all: eassumption.
Qed.

Lemma rtc_be_sound Γ l T t u :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ⇛βη* u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros. be_rtc_cong rtc_sound. all: eassumption.
Qed.

Lemma rtc_be_typing Γ l T t u :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ⇛βη* u : T →
  Γ ⊢< l > u : T.
Proof.
  intros. eapply validity_conv_right. eapply rtc_be_sound. all: eassumption.
Qed.

(** ** Conversion is the equivalence closure of βη-reduction (Lemma 4.12)

  By induction on conversion, using the congruence rules of the
  reflexive-symmetric-transitive closure (Congruence.v). *)

Lemma conv_convr_gen :
  (∀ Γ l t A, Γ ⊢< l > t : A → True) ∧
  (∀ Γ l t u A, Γ ⊢< l > t ≡ u : A → convr Γ l A t u).
Proof.
  apply typing_mutind. all: try solve [ intros ; exact I ].
  - (* Π *)
    intros. be_rtc_cong rstc_Pi. all: eauto using validity_conv_left.
  - (* λ *)
    intros. be_rtc_cong rstc_lam. all: eauto using validity_conv_left.
  - (* application *)
    intros. be_rtc_cong rstc_app. all: eauto using validity_conv_left.
  - (* Σ *)
    intros. be_rtc_cong rstc_Sigma. all: eauto using validity_conv_left.
  - (* pair *)
    intros. be_rtc_cong rstc_pair. all: eauto using validity_conv_left.
  - (* first projection *)
    intros. be_rtc_cong rstc_pi1. all: eauto using validity_conv_left.
  - (* second projection *)
    intros. be_rtc_cong rstc_pi2. all: eauto using validity_conv_left.
  - (* successor *)
    intros. be_rtc_cong rstc_succ. assumption.
  - (* recursor *)
    intros. be_rtc_cong rstc_rec. all: eauto using validity_conv_left.
  - (* functional β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_beta. all: eassumption.
  - (* first projection β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_pi1pair. all: eassumption.
  - (* second projection β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_pi2pair. all: eassumption.
  - (* first recursor β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_rec_zero. all: eassumption.
  - (* second recursor β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_rec_succ. all: eassumption.
  - (* η for Π *)
    intros Γ i j A B t hA _ hB _ ht _. apply rst_step. right.
    eapply (peta_expand _ _ _ _ _ (Pi i j A B)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. all: assumption.
  - (* η for Σ *)
    intros Γ i j A B t hA _ hB _ ht _. apply rst_step. right.
    eapply (peta_expand _ _ _ _ _ (Sigma i j A B)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. all: assumption.
  - (* η for the unit type *)
    intros Γ l t ht _. apply rst_step. right.
    eapply (peta_expand _ _ _ _ _ (Unit l)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. eauto using validity_ty_ctx.
  - (* reflexivity *)
    intros. apply rst_refl.
  - (* symmetry *)
    intros. apply rst_sym. assumption.
  - (* transitivity *)
    intros. eapply rst_trans. all: eassumption.
  - (* conversion *)
    intros. be_rtc_cong rstc_conv. all: eassumption.
Qed.

(** Lemma 4.12 *)
Lemma conv_convr Γ l t u T :
  Γ ⊢< l > t ≡ u : T ↔ Γ ⊢< l > t : T ∧ convr Γ l T t u.
Proof.
  split.
  - intros h. split. 1: eauto using validity_conv_left.
    apply conv_convr_gen. assumption.
  - intros [ht h]. be_rtc_cong rstc_sound. all: eassumption.
Qed.

End Make.
