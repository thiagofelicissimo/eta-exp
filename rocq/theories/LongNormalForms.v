From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators Operators_Properties.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction AbstractRewriting ParallelBeta ParallelEta
  Commutation Confluence Postponement.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * Reducts of η-long β-normal forms (Section 10) *)

(** ** η-long β-normal forms

  Long normal forms [Γ ⊢nf v : A] and neutral forms [Γ ⊢ne n : A]. As in
  the paper, they are typed: a neutral form is a long normal form only at
  a base type or at [tNat], that is, at a type which is not negative. *)

Reserved Notation "Γ ⊢nf t : A" (at level 70, t at level 60, A at level 60).
Reserved Notation "Γ ⊢ne t : A" (at level 70, t at level 60, A at level 60).

Inductive long_nf : ctx → term → ty → Prop :=

| nf_lam Γ A B v :
    Γ ,, A ⊢nf v : B →
    Γ ⊢nf lam A v : A ⇒ B

| nf_pair Γ A B v1 v2 :
    Γ ⊢nf v1 : A →
    Γ ⊢nf v2 : B →
    Γ ⊢nf pair v1 v2 : A ⊗ B

| nf_star Γ :
    Γ ⊢nf star : tUnit

| nf_zero Γ :
    Γ ⊢nf zero : tNat

| nf_succ Γ v :
    Γ ⊢nf v : tNat →
    Γ ⊢nf succ v : tNat

| nf_ne Γ A n :
    Γ ⊢ne n : A →
    ¬ negative A →
    Γ ⊢nf n : A

with neutral : ctx → term → ty → Prop :=

| ne_var Γ x A :
    Γ ∋ x : A →
    Γ ⊢ne var x : A

| ne_app Γ A B n v :
    Γ ⊢ne n : A ⇒ B →
    Γ ⊢nf v : A →
    Γ ⊢ne app n v : B

| ne_pi1 Γ A B n :
    Γ ⊢ne n : A ⊗ B →
    Γ ⊢ne pi1 n : A

| ne_pi2 Γ A B n :
    Γ ⊢ne n : A ⊗ B →
    Γ ⊢ne pi2 n : B

| ne_rec Γ A n v1 v2 :
    Γ ⊢ne n : tNat →
    Γ ⊢nf v1 : A →
    Γ ,, tNat ,, A ⊢nf v2 : A →
    Γ ⊢ne rec A n v1 v2 : A

where "Γ ⊢nf t : A" := (long_nf Γ t A)
and "Γ ⊢ne t : A" := (neutral Γ t A).

Scheme long_nf_mut := Induction for long_nf Sort Prop
with neutral_mut := Induction for neutral Sort Prop.

Combined Scheme long_nf_neutral_mut from long_nf_mut, neutral_mut.

Lemma long_nf_neutral_typing :
  (∀ Γ v A, Γ ⊢nf v : A → Γ ⊢ v : A) ∧
  (∀ Γ n A, Γ ⊢ne n : A → Γ ⊢ n : A).
Proof.
  apply long_nf_neutral_mut.
  all: intros. all: try assumption. all: econstructor. all: eassumption.
Qed.

Lemma long_nf_typing Γ v A :
  Γ ⊢nf v : A →
  Γ ⊢ v : A.
Proof.
  apply long_nf_neutral_typing.
Qed.

Lemma neutral_typing Γ n A :
  Γ ⊢ne n : A →
  Γ ⊢ n : A.
Proof.
  apply long_nf_neutral_typing.
Qed.

Lemma neutral_not_intro Γ n A :
  Γ ⊢ne n : A →
  ¬ is_intro n.
Proof.
  intros h. destruct h. all: cbn. all: auto.
Qed.

(** Long normal forms and neutral forms are β-normal. *)

Lemma long_nf_neutral_beta_normal :
  (∀ Γ v A, Γ ⊢nf v : A → beta_normal v) ∧
  (∀ Γ n A, Γ ⊢ne n : A → beta_normal n).
Proof.
  apply long_nf_neutral_mut.
  all: intros.
  all: intros u hu.
  all: unfold beta_normal in *.
  all: inversion hu ; subst.
  (* β-redexes would have an introduction as a neutral principal argument *)
  all: try solve [ match goal with h : _ ⊢ne _ : _ |- _ =>
    apply (neutral_not_intro _ _ _ h) ; cbn ; auto
  end ].
  (* congruences *)
  all: match goal with H : ∀ u, ¬ ?v →β u, h : ?v →β _ |- _ => exact (H _ h) end.
Qed.

Lemma long_nf_beta_normal Γ v A :
  Γ ⊢nf v : A →
  beta_normal v.
Proof.
  apply long_nf_neutral_beta_normal.
Qed.

(** ** Complete developments undo expansions of long normal forms
    (Lemma 10.2) *)

Lemma eta_n_intro A k c :
  is_intro c →
  is_intro (eta_n A k c).
Proof.
  intros h. induction k.
  - assumption.
  - rewrite eta_n_S. destruct (negative_dec A) as [hA | hA].
    + apply eta_exp_intro. assumption.
    + rewrite eta_exp_not_negative. all: assumption.
Qed.

Lemma cd_eta_n_intro Γ A k c :
  Γ ⊢ c : A →
  is_intro c →
  cd (eta_n A k c) = cd c.
Proof.
  intros h hc. induction k.
  - reflexivity.
  - rewrite eta_n_S. erewrite cd_eta_exp_intro.
    + assumption.
    + apply typing_eta_n. eassumption.
    + apply eta_n_intro. assumption.
Qed.

Lemma pred_eta_unique_ty' Γ t t2 A B :
  Γ ⊢ t : A →
  Γ ⊢ t ⇛η t2 : B →
  A = B.
Proof.
  intros h1 h2. eapply typing_unique. 1: eassumption.
  eapply pred_eta_typing_l. eassumption.
Qed.

Lemma long_cd :
  (∀ Γ v A, Γ ⊢nf v : A → ∀ u, Γ ⊢ v ⇛η u : A → cd u = v) ∧
  (∀ Γ n A, Γ ⊢ne n : A → ∀ u, Γ ⊢ n ⇛η u : A →
    ∃ k c, u = eta_n A k c ∧ ¬ is_intro c ∧ cd c = n).
Proof.
  apply long_nf_neutral_mut.
  all: intros.
  all: match goal with h : _ ⊢ _ ⇛η _ : _ |- _ =>
    apply pred_eta_inv in h as (k & c & hc & ->)
  end.
  - (* abstraction *)
    inversion hc. subst.
    rewrite cd_eta_n_intro with (Γ := Γ).
    2:{ eapply pred_eta_typing_r, pred_eta_cong_pred_eta. eassumption. }
    2: cbn ; auto.
    cbn. f_equal. eauto.
  - (* pair *)
    inversion hc. subst.
    rewrite cd_eta_n_intro with (Γ := Γ).
    2:{ eapply pred_eta_typing_r, pred_eta_cong_pred_eta. eassumption. }
    2: cbn ; auto.
    cbn. f_equal. all: eauto.
  - (* unit *)
    inversion hc. subst.
    rewrite cd_eta_n_intro with (Γ := Γ). 2: constructor. 2: cbn ; auto.
    reflexivity.
  - (* zero *)
    inversion hc. subst.
    rewrite eta_n_not_negative. 2: apply not_negative_nat.
    reflexivity.
  - (* successor *)
    inversion hc. subst.
    rewrite eta_n_not_negative. 2: apply not_negative_nat.
    cbn. f_equal. eauto.
  - (* neutral *)
    rewrite eta_n_not_negative. 2: assumption.
    edestruct H as (j & d & e & hd & hcd).
    1: apply pred_eta_cong_pred_eta ; eassumption.
    rewrite eta_n_not_negative in e. 2: assumption.
    subst. reflexivity.
  - (* variable *)
    inversion hc. subst.
    do 2 eexists. split. 2: split.
    + reflexivity.
    + cbn. auto.
    + reflexivity.
  - (* application *)
    inversion hc. subst.
    match goal with h : _ ⊢ n ⇛η _ : ?A' ⇒ _ |- _ =>
      assert (e : A ⇒ B = A' ⇒ B) by (
        eapply pred_eta_unique_ty' ; [ apply neutral_typing ; eassumption | eassumption ]
      ) ;
      inversion e ; subst
    end.
    match goal with h : _ ⊢ n ⇛η _ : _ |- _ =>
      destruct (H _ h) as (j & d & -> & hd & hcd)
    end.
    do 2 eexists. split. 2: split.
    + reflexivity.
    + cbn. auto.
    + rewrite cd_app_eta_n.
      rewrite cd_app_nonlam.
      2:{ destruct d. all: cbn in *. all: auto. }
      f_equal. 1: assumption.
      eauto.
  - (* first projection *)
    inversion hc. subst.
    match goal with h : _ ⊢ n ⇛η _ : _ ⊗ ?B' |- _ =>
      assert (e : A ⊗ B = A ⊗ B') by (
        eapply pred_eta_unique_ty' ; [ apply neutral_typing ; eassumption | eassumption ]
      ) ;
      inversion e ; subst
    end.
    match goal with h : _ ⊢ n ⇛η _ : _ |- _ =>
      destruct (H _ h) as (j & d & -> & hd & hcd)
    end.
    do 2 eexists. split. 2: split.
    + reflexivity.
    + cbn. auto.
    + rewrite cd_pi1_eta_n.
      rewrite cd_pi1_nonpair.
      2:{ destruct d. all: cbn in *. all: auto. }
      f_equal. assumption.
  - (* second projection *)
    inversion hc. subst.
    match goal with h : _ ⊢ n ⇛η _ : ?A' ⊗ _ |- _ =>
      assert (e : A ⊗ B = A' ⊗ B) by (
        eapply pred_eta_unique_ty' ; [ apply neutral_typing ; eassumption | eassumption ]
      ) ;
      inversion e ; subst
    end.
    match goal with h : _ ⊢ n ⇛η _ : _ |- _ =>
      destruct (H _ h) as (j & d & -> & hd & hcd)
    end.
    do 2 eexists. split. 2: split.
    + reflexivity.
    + cbn. auto.
    + rewrite cd_pi2_eta_n.
      rewrite cd_pi2_nonpair.
      2:{ destruct d. all: cbn in *. all: auto. }
      f_equal. assumption.
  - (* recursor *)
    inversion hc. subst.
    match goal with h : _ ⊢ n ⇛η _ : _ |- _ =>
      destruct (H _ h) as (j & d & e & hd & hcd)
    end.
    rewrite eta_n_not_negative in e. 2: apply not_negative_nat.
    subst.
    do 2 eexists. split. 2: split.
    + reflexivity.
    + cbn. auto.
    + rewrite cd_rec_nonnum.
      2:{ destruct d. all: cbn in *. all: auto. }
      f_equal. all: eauto.
Qed.

Corollary long_nf_cd Γ v u A :
  Γ ⊢nf v : A →
  Γ ⊢ v ⇛η u : A →
  cd u = v.
Proof.
  intros hv hu. eapply long_cd. all: eassumption.
Qed.

(** ** βη-reducts of long normal forms β-reduce back to them *)

Lemma beta_normal_red_beta_star t u :
  beta_normal t →
  t →β* u →
  u = t.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h.
  destruct h as [| v w h _].
  - reflexivity.
  - exfalso. eapply ht. eassumption.
Qed.

Section LongBack.

Context (Γ : ctx) (A : ty).

(** Lemma 10.3 *)

Lemma long_back t u :
  Γ ⊢nf t : A →
  clos_refl_trans term (pred_beta_eta Γ A) t u →
  clos_refl_trans term (pred_beta_ty Γ A) u t.
Proof.
  intros ht h.
  apply clos_rt_rtn1_iff in h.
  induction h as [| a u [ha | ha] _ IH].
  - apply rt_refl.
  - (* β-step *)
    destruct (strip _ _ (proj1 (diamond_commute _) (pred_beta_ty_diamond Γ A)) a u t ha IH)
      as (d & hud & [_ htd]).
    apply beta_normal_pred_beta in htd as ->.
    2: eapply long_nf_beta_normal ; eassumption.
    assumption.
  - (* η-step *)
    destruct (strip _ _ (commute_sym _ _ (pred_beta_eta_ty_commute Γ A)) a u t ha IH)
      as (d & hud & htd).
    eapply rt_trans. 1: eassumption.
    apply rt_step. split.
    + eapply pred_eta_typing_r. eassumption.
    + erewrite <- long_nf_cd. 2,3: eassumption.
      apply pred_beta_cd.
Qed.

(** Theorem 10.4 *)

Theorem long_nf_back t u :
  Γ ⊢nf t : A →
  Γ ⊢ t →βη* u : A →
  u →β* t.
Proof.
  intros ht h.
  apply (pred_beta_ty_star_red_beta_star Γ A).
  apply long_back. 1: assumption.
  eapply star_incl. 2: eassumption.
  apply red_beta_eta_pred_beta_eta.
Qed.

(** Church–Rosser (Lemma 10.5) *)

Lemma church_rosser t u :
  Γ ⊢ t =βη u : A →
  ∃ w, Γ ⊢ t →βη* w : A ∧ Γ ⊢ u →βη* w : A.
Proof.
  intros h. induction h as [t u h | t | t u _ (w & h1 & h2) | t u v _ (w1 & h1 & h1') _ (w2 & h2 & h2')].
  - exists u. split.
    + apply rt_step. assumption.
    + apply rt_refl.
  - exists t. split. all: apply rt_refl.
  - exists w. split. all: assumption.
  - destruct (red_beta_eta_confluent Γ A u w1 w2 h1' h2) as (w & hw1 & hw2).
    exists w. split.
    + eapply rt_trans. all: eassumption.
    + eapply rt_trans. all: eassumption.
Qed.

(** Uniqueness of η-long β-normal forms (Corollary 10.6) *)

Corollary long_nf_unique v v' :
  Γ ⊢nf v : A →
  Γ ⊢nf v' : A →
  Γ ⊢ v =βη v' : A →
  v = v'.
Proof.
  intros hv hv' h.
  destruct (church_rosser v v' h) as (w & h1 & h2).
  apply long_nf_back in h1. 2: assumption.
  apply long_nf_back in h2. 2: assumption.
  destruct (red_beta_confluent w v v' h1 h2) as (w' & h1' & h2').
  apply beta_normal_red_beta_star in h1'. 2: eapply long_nf_beta_normal ; eassumption.
  apply beta_normal_red_beta_star in h2'. 2: eapply long_nf_beta_normal ; eassumption.
  congruence.
Qed.

(** Long factorisation (Theorem 10.7) *)

Theorem long_factorisation t u :
  Γ ⊢ t =βη u : A →
  Γ ⊢nf u : A →
  ∃ v, t →β* v ∧ Γ ⊢ v →η* u : A.
Proof.
  intros h hu.
  destruct (church_rosser t u h) as (w & h1 & h2).
  pose proof (long_nf_back _ _ hu h2) as hw.
  apply normal_postponement.
  2: eapply long_nf_beta_normal ; eassumption.
  eapply rt_trans. 1: eassumption.
  apply red_beta_star_red_beta_eta_star. 2: assumption.
  eapply red_beta_eta_star_typing. 2: eassumption.
  apply long_nf_typing. assumption.
Qed.

End LongBack.
