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

Section SpineInjectivity.

Context `{HI : Injectivity}.

(** ** Reducts of spines at non-negative types (Lemma 14.1, generalising Lemma 10.9(2))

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

(** Lemma 14.1 *)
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

(** ** Injectivity of spines at non-negative types (Theorem 14.2) *)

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

(** Theorem 14.2 *)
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
