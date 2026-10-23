From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators Operators_Properties.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction AbstractRewriting ParallelBeta ParallelEta HeadReduction
  Confluence Postponement LongNormalForms LeftmostOutermost.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * Completeness of type-directed normalisation (Section 12) *)

(** ** The algorithm

  [Γ ⊢ t ↘ v : A] means that [t] normalises to [v] at type [A], and
  [Γ ⊢ m ↘ne n : A] that the spine [m] normalises to [n] at type [A].
  The rules have no typing premises: the theorems below assume that the
  input is well typed where they need it. Because recursors are annotated
  with their type, a derivation of [Γ ⊢ m ↘ne n : A] determines the type
  of [m] ([algo_ne_unique_ty]). *)

Reserved Notation "Γ ⊢ t ↘ v : A"
  (at level 70, t at level 60, v at level 60, A at level 60).
Reserved Notation "Γ ⊢ t ↘ne v : A"
  (at level 70, t at level 60, v at level 60, A at level 60).

Inductive algo : ctx → term → term → ty → Prop :=

| algo_arr Γ A B t v :
    Γ ,, A ⊢ app (S ⋅ t) (var 0) ↘ v : B →
    Γ ⊢ t ↘ lam A v : A ⇒ B

| algo_prod Γ A B t v1 v2 :
    Γ ⊢ pi1 t ↘ v1 : A →
    Γ ⊢ pi2 t ↘ v2 : B →
    Γ ⊢ t ↘ pair v1 v2 : A ⊗ B

| algo_unit Γ t :
    Γ ⊢ t ↘ star : tUnit

| algo_zero Γ t :
    t →w* zero →
    Γ ⊢ t ↘ zero : tNat

| algo_succ Γ t m v :
    t →w* succ m →
    Γ ⊢ m ↘ v : tNat →
    Γ ⊢ t ↘ succ v : tNat

| algo_neutral Γ A t h n :
    ¬ negative A →
    t →w* h →
    Γ ⊢ h ↘ne n : A →
    Γ ⊢ t ↘ n : A

with algo_ne : ctx → term → term → ty → Prop :=

| algo_var Γ x A :
    Γ ∋ x : A →
    Γ ⊢ var x ↘ne var x : A

| algo_app Γ A B m n q v :
    Γ ⊢ m ↘ne n : A ⇒ B →
    Γ ⊢ q ↘ v : A →
    Γ ⊢ app m q ↘ne app n v : B

| algo_pi1 Γ A B m n :
    Γ ⊢ m ↘ne n : A ⊗ B →
    Γ ⊢ pi1 m ↘ne pi1 n : A

| algo_pi2 Γ A B m n :
    Γ ⊢ m ↘ne n : A ⊗ B →
    Γ ⊢ pi2 m ↘ne pi2 n : B

| algo_rec Γ A m n a v1 b v2 :
    Γ ⊢ m ↘ne n : tNat →
    Γ ⊢ a ↘ v1 : A →
    Γ ,, tNat ,, A ⊢ b ↘ v2 : A →
    Γ ⊢ rec A m a b ↘ne rec A n v1 v2 : A

where "Γ ⊢ t ↘ v : A" := (algo Γ t v A)
and "Γ ⊢ t ↘ne v : A" := (algo_ne Γ t v A).

Scheme algo_mut := Induction for algo Sort Prop
with algo_ne_mut := Induction for algo_ne Sort Prop.

Combined Scheme algo_algo_ne_mut from algo_mut, algo_ne_mut.

(** ** Conversion *)

Lemma red_beta_eta_star_conv Γ A t u :
  Γ ⊢ t →βη* u : A →
  Γ ⊢ t =βη u : A.
Proof.
  apply clos_rt_clos_rst.
Qed.

Lemma conv_typing Γ A t u :
  Γ ⊢ t =βη u : A →
  Γ ⊢ t : A ↔ Γ ⊢ u : A.
Proof.
  intros h. induction h as [t u h | | | ].
  - apply red_beta_eta_typing in h. intuition auto.
  - reflexivity.
  - symmetry. assumption.
  - etransitivity. all: eassumption.
Qed.

Lemma conv_ctx (f : term → term) Γ A Δ B t u :
  (∀ x y, Γ ⊢ x →βη y : A → Δ ⊢ f x →βη f y : B) →
  Γ ⊢ t =βη u : A →
  Δ ⊢ f t =βη f u : B.
Proof.
  intros hf h. induction h.
  - apply rst_step. auto.
  - apply rst_refl.
  - apply rst_sym. assumption.
  - eapply rst_trans. all: eassumption.
Qed.

Lemma red_eta_ren Γ Δ ρ t u A :
  Γ ⊢ t →η u : A →
  ren_typing Δ ρ Γ →
  Δ ⊢ ρ ⋅ t →η ρ ⋅ u : A.
Proof.
  intros h. induction h in Δ, ρ |- *.
  all: intros hρ.
  all: try solve [
    cbn ; econstructor ; eauto using typing_ren, ren_typing_up
  ].
  rewrite eta_exp_ren. constructor. 1: assumption.
  eapply typing_ren. all: eassumption.
Qed.

Ltac typ :=
  solve [ eauto using typing, typing_red_beta, typing_shift, typing_subst_one,
    red_eta_typing_l, red_eta_typing_r ].

Ltac conv_step :=
  intros ? ? [? ? ? ? | ? ? ?] ;
  [ apply be_beta ; [ typ | constructor ; assumption ]
  | apply be_eta ; econstructor ; solve [ eassumption | typ ] ].

Lemma conv_lam Γ A B t u :
  Γ ,, A ⊢ t =βη u : B →
  Γ ⊢ lam A t =βη lam A u : A ⇒ B.
Proof.
  apply conv_ctx. conv_step.
Qed.

Lemma conv_app_l Γ A B t u q :
  Γ ⊢ q : A →
  Γ ⊢ t =βη u : A ⇒ B →
  Γ ⊢ app t q =βη app u q : B.
Proof.
  intros hq. apply (conv_ctx (λ t, app t q)). conv_step.
Qed.

Lemma conv_app_r Γ A B t q q' :
  Γ ⊢ t : A ⇒ B →
  Γ ⊢ q =βη q' : A →
  Γ ⊢ app t q =βη app t q' : B.
Proof.
  intros ht. apply conv_ctx. conv_step.
Qed.

Lemma conv_pair_l Γ A B t t' u :
  Γ ⊢ u : B →
  Γ ⊢ t =βη t' : A →
  Γ ⊢ pair t u =βη pair t' u : A ⊗ B.
Proof.
  intros hu. apply (conv_ctx (λ t, pair t u)). conv_step.
Qed.

Lemma conv_pair_r Γ A B t u u' :
  Γ ⊢ t : A →
  Γ ⊢ u =βη u' : B →
  Γ ⊢ pair t u =βη pair t u' : A ⊗ B.
Proof.
  intros ht. apply conv_ctx. conv_step.
Qed.

Lemma conv_pi1 Γ A B t u :
  Γ ⊢ t =βη u : A ⊗ B →
  Γ ⊢ pi1 t =βη pi1 u : A.
Proof.
  apply conv_ctx. conv_step.
Qed.

Lemma conv_pi2 Γ A B t u :
  Γ ⊢ t =βη u : A ⊗ B →
  Γ ⊢ pi2 t =βη pi2 u : B.
Proof.
  apply conv_ctx. conv_step.
Qed.

Lemma conv_succ Γ t u :
  Γ ⊢ t =βη u : tNat →
  Γ ⊢ succ t =βη succ u : tNat.
Proof.
  apply conv_ctx. conv_step.
Qed.

Lemma conv_rec_n Γ A n n' a b :
  Γ ⊢ a : A →
  Γ ,, tNat ,, A ⊢ b : A →
  Γ ⊢ n =βη n' : tNat →
  Γ ⊢ rec A n a b =βη rec A n' a b : A.
Proof.
  intros ha hb. apply (conv_ctx (λ n, rec A n a b)). conv_step.
Qed.

Lemma conv_rec_a Γ A n a a' b :
  Γ ⊢ n : tNat →
  Γ ,, tNat ,, A ⊢ b : A →
  Γ ⊢ a =βη a' : A →
  Γ ⊢ rec A n a b =βη rec A n a' b : A.
Proof.
  intros hn hb. apply (conv_ctx (λ a, rec A n a b)). conv_step.
Qed.

Lemma conv_rec_b Γ A n a b b' :
  Γ ⊢ n : tNat →
  Γ ⊢ a : A →
  Γ ,, tNat ,, A ⊢ b =βη b' : A →
  Γ ⊢ rec A n a b =βη rec A n a b' : A.
Proof.
  intros hn ha. apply conv_ctx. conv_step.
Qed.

Lemma conv_eta_arg Γ A B t u :
  Γ ⊢ t =βη u : A ⇒ B →
  Γ ,, A ⊢ app (S ⋅ t) (var 0) =βη app (S ⋅ u) (var 0) : B.
Proof.
  apply (conv_ctx (λ t, app (S ⋅ t) (var 0))).
  intros x y [? ? hx hβ | ? ? hη].
  - apply be_beta.
    + econstructor. 1: apply typing_shift ; eassumption.
      constructor. reflexivity.
    + constructor. apply red_beta_ren. assumption.
  - apply be_eta. econstructor.
    + eapply red_eta_ren. 1: eassumption. apply ren_typing_shift.
    + constructor. reflexivity.
Qed.

Lemma red_beta_star_conv Γ A t u :
  Γ ⊢ t : A →
  t →β* u →
  Γ ⊢ t =βη u : A.
Proof.
  intros ht h. apply red_beta_eta_star_conv.
  apply red_beta_star_red_beta_eta_star. all: assumption.
Qed.

Lemma red_eta_star_conv Γ A t u :
  Γ ⊢ t →η* u : A →
  Γ ⊢ t =βη u : A.
Proof.
  intros h. apply red_beta_eta_star_conv.
  eapply star_incl. 2: eassumption.
  intros x y hxy. apply be_eta. assumption.
Qed.

Lemma red_w_star_red_beta_star t u :
  t →w* u →
  t →β* u.
Proof.
  intros h. apply red_lo_star_red_beta_star, red_w_star_red_lo_star.
  assumption.
Qed.

(** ** Inversion of [→η*] (Lemma 12.1)

  We state it for typed targets, and also give the types of the
  components. *)

Lemma red_eta_star_typing_back Γ A t u :
  Γ ⊢ u : A →
  Γ ⊢ t →η* u : A →
  Γ ⊢ t : A.
Proof.
  intros hu h. induction h.
  - eapply red_eta_typing_l. eassumption.
  - assumption.
  - eauto.
Qed.

Lemma red_eta_star_inv_var Γ A v x :
  Γ ⊢ v →η* var x : A →
  v = var x.
Proof.
  intros h. apply clos_rt_rtn1_iff in h.
  remember (var x) as u eqn:e. destruct h as [| y z h _].
  - subst. reflexivity.
  - subst. inversion h. subst.
    match goal with h : negative _ |- _ => destruct h end.
    all: discriminate.
Qed.

Lemma red_eta_star_inv_zero Γ A v :
  Γ ⊢ v →η* zero : A →
  v = zero.
Proof.
  intros h. apply clos_rt_rtn1_iff in h.
  remember (zero) as u eqn:e. destruct h as [| y z h _].
  - subst. reflexivity.
  - subst. inversion h. subst.
    match goal with h : negative _ |- _ => destruct h end.
    all: discriminate.
Qed.

Lemma red_eta_star_inv_succ Γ v w :
  Γ ⊢ v →η* succ w : tNat →
  ∃ v', v = succ v' ∧ Γ ⊢ v' →η* w : tNat.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (succ w) as u eqn:e. induction h in w, e |- *.
  - subst. eexists. split. 1: reflexivity. apply rt_refl.
  - subst. destruct (IHh w eq_refl) as (v' & -> & hv').
    inversion H ; subst.
    + match goal with h : negative _ |- _ => inversion h end.
    + eexists. split. 1: reflexivity.
      eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
Qed.

Lemma red_eta_star_inv_app Γ T v w1 w2 :
  Γ ⊢ app w1 w2 : T →
  Γ ⊢ v →η* app w1 w2 : T →
  ∃ C v1 v2,
    v = app v1 v2 ∧
    Γ ⊢ v1 →η* w1 : C ⇒ T ∧
    Γ ⊢ v2 →η* w2 : C ∧
    Γ ⊢ w1 : C ⇒ T.
Proof.
  intros hw h. apply clos_rt_rt1n_iff in h.
  remember (app w1 w2) as u eqn:e. induction h in w1, w2, e, hw |- *.
  - subst. inversion hw. subst.
    do 3 eexists. split. 1: reflexivity.
    split. 2: split. 1,2: apply rt_refl.
    eassumption.
  - subst. destruct (IHh w1 w2 eq_refl hw) as (C & v1 & v2 & -> & h1 & h2 & hw1).
    pose proof (red_eta_star_typing_back _ _ _ _ hw1 h1) as hv1.
    inversion H ; subst.
    + match goal with h : negative _ |- _ => destruct h end.
      all: discriminate.
    + match goal with h : _ ⊢ _ →η v1 : ?C' ⇒ T |- _ =>
        assert (e : C' ⇒ T = C ⇒ T) by (
          eapply typing_unique ; [ eapply red_eta_typing_r ; eassumption | eassumption ]
        ) ;
        inversion e ; subst
      end.
      do 3 eexists. split. 1: reflexivity.
      split. 2: split. 2,3: eassumption.
      eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
    + match goal with h : _ ⊢ _ : ?C' ⇒ T |- _ =>
        assert (e : C' ⇒ T = C ⇒ T) by (
          eapply typing_unique ; eassumption
        ) ;
        inversion e ; subst
      end.
      do 3 eexists. split. 1: reflexivity.
      split. 2: split. 1,3: eassumption.
      eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
Qed.

Lemma red_eta_star_inv_pi1 Γ T v w1 :
  Γ ⊢ pi1 w1 : T →
  Γ ⊢ v →η* pi1 w1 : T →
  ∃ C v1,
    v = pi1 v1 ∧
    Γ ⊢ v1 →η* w1 : T ⊗ C ∧
    Γ ⊢ w1 : T ⊗ C.
Proof.
  intros hw h. apply clos_rt_rt1n_iff in h.
  remember (pi1 w1) as u eqn:e. induction h in w1, e, hw |- *.
  - subst. inversion hw. subst.
    do 2 eexists. split. 1: reflexivity.
    split. 1: apply rt_refl.
    eassumption.
  - subst. destruct (IHh w1 eq_refl hw) as (C & v1 & -> & h1 & hw1).
    pose proof (red_eta_star_typing_back _ _ _ _ hw1 h1) as hv1.
    inversion H ; subst.
    + match goal with h : negative _ |- _ => destruct h end.
      all: discriminate.
    + match goal with h : _ ⊢ _ →η v1 : T ⊗ ?C' |- _ =>
        assert (e : T ⊗ C' = T ⊗ C) by (
          eapply typing_unique ; [ eapply red_eta_typing_r ; eassumption | eassumption ]
        ) ;
        inversion e ; subst
      end.
      do 2 eexists. split. 1: reflexivity.
      split. 2: eassumption.
      eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
Qed.

Lemma red_eta_star_inv_pi2 Γ T v w1 :
  Γ ⊢ pi2 w1 : T →
  Γ ⊢ v →η* pi2 w1 : T →
  ∃ C v1,
    v = pi2 v1 ∧
    Γ ⊢ v1 →η* w1 : C ⊗ T ∧
    Γ ⊢ w1 : C ⊗ T.
Proof.
  intros hw h. apply clos_rt_rt1n_iff in h.
  remember (pi2 w1) as u eqn:e. induction h in w1, e, hw |- *.
  - subst. inversion hw. subst.
    do 2 eexists. split. 1: reflexivity.
    split. 1: apply rt_refl.
    eassumption.
  - subst. destruct (IHh w1 eq_refl hw) as (C & v1 & -> & h1 & hw1).
    pose proof (red_eta_star_typing_back _ _ _ _ hw1 h1) as hv1.
    inversion H ; subst.
    + match goal with h : negative _ |- _ => destruct h end.
      all: discriminate.
    + match goal with h : _ ⊢ _ →η v1 : ?C' ⊗ T |- _ =>
        assert (e : C' ⊗ T = C ⊗ T) by (
          eapply typing_unique ; [ eapply red_eta_typing_r ; eassumption | eassumption ]
        ) ;
        inversion e ; subst
      end.
      do 2 eexists. split. 1: reflexivity.
      split. 2: eassumption.
      eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
Qed.

Lemma red_eta_star_inv_rec Γ T S v w1 w2 w3 :
  Γ ⊢ v →η* rec S w1 w2 w3 : T →
  ∃ v1 v2 v3,
    v = rec S v1 v2 v3 ∧
    Γ ⊢ v1 →η* w1 : tNat ∧
    Γ ⊢ v2 →η* w2 : T ∧
    Γ ,, tNat ,, T ⊢ v3 →η* w3 : T.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (rec S w1 w2 w3) as u eqn:e. induction h in w1, w2, w3, e |- *.
  - subst. do 3 eexists. split. 1: reflexivity.
    split. 2: split. all: apply rt_refl.
  - subst. destruct (IHh w1 w2 w3 eq_refl) as (v1 & v2 & v3 & -> & h1 & h2 & h3).
    inversion H ; subst.
    + match goal with h : negative _ |- _ => destruct h end.
      all: discriminate.
    + do 3 eexists. split. 1: reflexivity.
      split. 2: split. 2,3: eassumption.
      eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
    + do 3 eexists. split. 1: reflexivity.
      split. 2: split. 1,3: eassumption.
      eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
    + do 3 eexists. split. 1: reflexivity.
      split. 2: split. 1,2: eassumption.
      eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
Qed.

(** ** Completeness (Theorem 12.2) *)

Lemma pred_iota_star_typing Γ s u A :
  Γ ⊢ s : A →
  s ⇛ι* u →
  Γ ⊢ u : A.
Proof.
  intros hs h. eapply typing_red_beta_star. 1: eassumption.
  apply pred_iota_star_red_beta_star. assumption.
Qed.

(** From [t =βη u] with [u] a long normal form to [t →w* s ⇛ι* v →η* u]. *)

Lemma conv_long_nf_factorise Γ A t u :
  Γ ⊢ t =βη u : A →
  Γ ⊢nf u : A →
  ∃ s v, t →w* s ∧ s ⇛ι* v ∧ Γ ⊢ v →η* u : A.
Proof.
  intros h hu.
  destruct (long_factorisation Γ A t u h hu) as (v & hv & hv').
  destruct (w_factorisation t v hv) as (s & hs & hs').
  eauto.
Qed.

Theorem algo_complete_mut :
  (∀ Γ u A, Γ ⊢nf u : A →
    ∀ t, Γ ⊢ t =βη u : A → Γ ⊢ t ↘ u : A) ∧
  (∀ Γ n A, Γ ⊢ne n : A →
    ∀ m w, Γ ⊢ m : A → m ⇛ι* w → Γ ⊢ w →η* n : A → Γ ⊢ m ↘ne n : A).
Proof.
  apply long_nf_neutral_mut.
  - (* abstraction *)
    intros Γ A B v hv IH t h.
    assert (ht : Γ ⊢ t : A ⇒ B).
    { apply (conv_typing _ _ _ _ h). constructor. apply long_nf_typing. assumption. }
    constructor.
    apply IH.
    eapply rst_trans. 1: apply conv_eta_arg ; eassumption.
    apply rst_step. apply be_beta.
    + econstructor. 2: constructor ; reflexivity.
      apply typing_shift. constructor. apply long_nf_typing. assumption.
    + cbn. replace v with ((upRen_term_term S ⋅ v) <[ (var 0) .. ]) at 2.
      * constructor.
      * apply subst_up_shift_var_zero.
  - (* pair *)
    intros Γ A B v1 v2 hv1 IH1 hv2 IH2 t h.
    assert (ht : Γ ⊢ t : A ⊗ B).
    { apply (conv_typing _ _ _ _ h). constructor. all: apply long_nf_typing. all: assumption. }
    constructor.
    + apply IH1. eapply rst_trans. 1: eapply conv_pi1 ; eassumption.
      apply rst_step. apply be_beta. 2: constructor.
      econstructor. constructor. all: apply long_nf_typing. all: eassumption.
    + apply IH2. eapply rst_trans. 1: eapply conv_pi2 ; eassumption.
      apply rst_step. apply be_beta. 2: constructor.
      econstructor. constructor. all: apply long_nf_typing. all: eassumption.
  - (* unit *)
    intros Γ t h. constructor.
  - (* zero *)
    intros Γ t h.
    assert (ht : Γ ⊢ t : tNat).
    { apply (conv_typing _ _ _ _ h). constructor. }
    destruct (conv_long_nf_factorise _ _ _ _ h) as (s & v & hs & hsv & hv).
    1: constructor.
    apply red_eta_star_inv_zero in hv as ->.
    apply pred_iota_star_inv_zero in hsv as ->.
    constructor. assumption.
  - (* successor *)
    intros Γ u hu IH t h.
    assert (ht : Γ ⊢ t : tNat).
    { apply (conv_typing _ _ _ _ h). constructor. apply long_nf_typing. assumption. }
    destruct (conv_long_nf_factorise _ _ _ _ h) as (s & v & hs & hsv & hv).
    1: constructor ; assumption.
    apply red_eta_star_inv_succ in hv as (v' & -> & hv').
    apply pred_iota_star_inv_succ in hsv as (s' & -> & hs').
    assert (hst : Γ ⊢ succ s' : tNat).
    { eapply typing_red_beta_star. 1: eassumption.
      apply red_w_star_red_beta_star. assumption. }
    inversion hst. subst.
    econstructor. 1: eassumption.
    apply IH. eapply rst_trans.
    + apply red_beta_star_conv. all: eassumption.
    + apply red_eta_star_conv. assumption.
  - (* neutral *)
    intros Γ A n hn IH hA t h.
    assert (ht : Γ ⊢ t : A).
    { apply (conv_typing _ _ _ _ h). apply neutral_typing. assumption. }
    destruct (conv_long_nf_factorise _ _ _ _ h) as (s & v & hs & hsv & hv).
    1: constructor ; assumption.
    econstructor. 1-2: eassumption.
    eapply IH. 2,3: eassumption.
    eapply typing_red_beta_star. 1: eassumption.
    apply red_w_star_red_beta_star. assumption.
  - (* variable *)
    intros Γ x A hx m w hm hmw hw.
    apply red_eta_star_inv_var in hw as ->.
    apply pred_iota_star_inv_var in hmw as ->.
    constructor. assumption.
  - (* application *)
    intros Γ A B n v hn IHn hv IHv m w hm hmw hw.
    apply red_eta_star_inv_app in hw as (C & w1 & w2 & -> & hw1 & hw2 & hn').
    2: econstructor ; [ apply neutral_typing | apply long_nf_typing ] ; eassumption.
    assert (e : C ⇒ B = A ⇒ B).
    { eapply typing_unique. 1: eassumption. apply neutral_typing. assumption. }
    inversion e. subst. clear e.
    apply pred_iota_star_inv_app in hmw as (m1 & q & -> & hm1 & hq).
    inversion hm. subst.
    match goal with h : _ ⊢ m1 : ?C' ⇒ B |- _ =>
      assert (e : C' ⇒ B = A ⇒ B) by (
        eapply typing_unique ; [ eapply pred_iota_star_typing ; eassumption
        | eapply red_eta_star_typing_back ; eassumption ]
      ) ;
      inversion e ; subst ; clear e
    end.
    econstructor.
    + eapply IHn. all: eassumption.
    + apply IHv. eapply rst_trans.
      * apply red_beta_star_conv. all: eassumption.
      * apply red_eta_star_conv. assumption.
  - (* first projection *)
    intros Γ A B n hn IH m w hm hmw hw.
    apply red_eta_star_inv_pi1 in hw as (C & w1 & -> & hw1 & hn').
    2: econstructor ; apply neutral_typing ; eassumption.
    assert (e : A ⊗ C = A ⊗ B).
    { eapply typing_unique. 1: eassumption. apply neutral_typing. assumption. }
    inversion e. subst. clear e.
    apply pred_iota_star_inv_pi1 in hmw as (m1 & -> & hm1).
    inversion hm. subst.
    match goal with h : _ ⊢ m1 : A ⊗ ?C' |- _ =>
      assert (e : A ⊗ C' = A ⊗ B) by (
        eapply typing_unique ; [ eapply pred_iota_star_typing ; eassumption
        | eapply red_eta_star_typing_back ; eassumption ]
      ) ;
      inversion e ; subst ; clear e
    end.
    econstructor. eapply IH. all: eassumption.
  - (* second projection *)
    intros Γ A B n hn IH m w hm hmw hw.
    apply red_eta_star_inv_pi2 in hw as (C & w1 & -> & hw1 & hn').
    2: econstructor ; apply neutral_typing ; eassumption.
    assert (e : C ⊗ B = A ⊗ B).
    { eapply typing_unique. 1: eassumption. apply neutral_typing. assumption. }
    inversion e. subst. clear e.
    apply pred_iota_star_inv_pi2 in hmw as (m1 & -> & hm1).
    inversion hm. subst.
    match goal with h : _ ⊢ m1 : ?C' ⊗ B |- _ =>
      assert (e : C' ⊗ B = A ⊗ B) by (
        eapply typing_unique ; [ eapply pred_iota_star_typing ; eassumption
        | eapply red_eta_star_typing_back ; eassumption ]
      ) ;
      inversion e ; subst ; clear e
    end.
    econstructor. eapply IH. all: eassumption.
  - (* recursor *)
    intros Γ A n v1 v2 hn IHn hv1 IH1 hv2 IH2 m w hm hmw hw.
    apply red_eta_star_inv_rec in hw as (w1 & w2 & w3 & -> & hw1 & hw2 & hw3).
    apply pred_iota_star_inv_rec in hmw as (m1 & q1 & q2 & -> & hm1 & hq1 & hq2).
    inversion hm. subst.
    econstructor.
    + eapply IHn. all: eassumption.
    + apply IH1. eapply rst_trans.
      * apply red_beta_star_conv. all: eassumption.
      * apply red_eta_star_conv. assumption.
    + apply IH2. eapply rst_trans.
      * apply red_beta_star_conv. all: eassumption.
      * apply red_eta_star_conv. assumption.
Qed.

Theorem algo_complete Γ t u A :
  Γ ⊢ t =βη u : A →
  Γ ⊢nf u : A →
  Γ ⊢ t ↘ u : A.
Proof.
  intros h hu. eapply algo_complete_mut. all: eassumption.
Qed.

(** ** Soundness (Lemma 12.3) *)

(** A derivation for a spine determines the type of the spine. This relies
    on the type annotation of recursors. *)

Lemma algo_ne_unique_ty Γ m n A B :
  Γ ⊢ m ↘ne n : A →
  Γ ⊢ m : B →
  A = B.
Proof.
  intros h. induction h in B |- *.
  all: intros hm. all: inversion hm. all: subst.
  - unfold varty in *. congruence.
  - match goal with h : _ ⊢ m : _ |- _ => apply IHh in h end.
    congruence.
  - match goal with h : _ ⊢ m : _ |- _ => apply IHh in h end.
    congruence.
  - match goal with h : _ ⊢ m : _ |- _ => apply IHh in h end.
    congruence.
  - reflexivity.
Qed.

Theorem algo_sound_mut :
  (∀ Γ t v A, Γ ⊢ t ↘ v : A →
    Γ ⊢ t : A → Γ ⊢nf v : A ∧ Γ ⊢ t =βη v : A) ∧
  (∀ Γ m n A, Γ ⊢ m ↘ne n : A →
    Γ ⊢ m : A → Γ ⊢ne n : A ∧ Γ ⊢ m =βη n : A).
Proof.
  apply algo_algo_ne_mut.
  - (* arrow *)
    intros Γ A B t v h IH ht.
    destruct IH as (hv & IH).
    { econstructor. 1: apply typing_shift ; eassumption.
      constructor. reflexivity. }
    split.
    + constructor. assumption.
    + eapply rst_trans.
      * apply rst_step. apply be_eta.
        apply (eta_root Γ (A ⇒ B)). 1: constructor. assumption.
      * cbn. apply conv_lam. assumption.
  - (* product *)
    intros Γ A B t v1 v2 h1 IH1 h2 IH2 ht.
    destruct IH1 as (hv1 & IH1). 1: econstructor ; eassumption.
    destruct IH2 as (hv2 & IH2). 1: econstructor ; eassumption.
    split.
    + constructor. all: assumption.
    + eapply rst_trans.
      * apply rst_step. apply be_eta.
        apply (eta_root Γ (A ⊗ B)). 1: constructor. assumption.
      * cbn. eapply rst_trans.
        -- apply conv_pair_l. 2: eassumption. econstructor. eassumption.
        -- apply conv_pair_r. 2: eassumption. apply long_nf_typing. assumption.
  - (* unit *)
    intros Γ t ht. split.
    + constructor.
    + apply rst_step. apply be_eta.
      apply (eta_root Γ tUnit). 1: constructor. assumption.
  - (* zero *)
    intros Γ t hw ht. split.
    + constructor.
    + apply red_beta_star_conv. 1: assumption.
      apply red_w_star_red_beta_star. assumption.
  - (* successor *)
    intros Γ t m v hw h IH ht.
    assert (hm : Γ ⊢ succ m : tNat).
    { eapply typing_red_beta_star. 1: eassumption.
      apply red_w_star_red_beta_star. assumption. }
    inversion hm. subst.
    destruct IH as (hv & IH). 1: assumption.
    split.
    + constructor. assumption.
    + eapply rst_trans.
      * apply red_beta_star_conv. 1: eassumption.
        apply red_w_star_red_beta_star. eassumption.
      * apply conv_succ. assumption.
  - (* neutral *)
    intros Γ A t h n hA hw hh IH ht.
    destruct IH as (hn & IH).
    { eapply typing_red_beta_star. 1: eassumption.
      apply red_w_star_red_beta_star. assumption. }
    split.
    + constructor. all: assumption.
    + eapply rst_trans. 2: eassumption.
      apply red_beta_star_conv. 1: assumption.
      apply red_w_star_red_beta_star. assumption.
  - (* variable *)
    intros Γ x A hx _. split.
    + constructor. assumption.
    + apply rst_refl.
  - (* application *)
    intros Γ A B m n q v hm IHm hq IHq ht.
    inversion ht. subst.
    match goal with h : _ ⊢ m : ?C ⇒ B |- _ =>
      pose proof (algo_ne_unique_ty _ _ _ _ _ hm h) as e ;
      inversion e ; subst ; clear e
    end.
    destruct IHm as (hn & IHm). 1: assumption.
    destruct IHq as (hv & IHq). 1: assumption.
    split.
    + econstructor. all: eassumption.
    + eapply rst_trans.
      * eapply conv_app_l. all: eassumption.
      * eapply conv_app_r. 2: eassumption.
        apply neutral_typing. assumption.
  - (* first projection *)
    intros Γ A B m n hm IH ht.
    inversion ht. subst.
    match goal with h : _ ⊢ m : A ⊗ ?C |- _ =>
      pose proof (algo_ne_unique_ty _ _ _ _ _ hm h) as e ;
      inversion e ; subst ; clear e
    end.
    destruct IH as (hn & IH). 1: assumption.
    split.
    + econstructor. eassumption.
    + eapply conv_pi1. eassumption.
  - (* second projection *)
    intros Γ A B m n hm IH ht.
    inversion ht. subst.
    match goal with h : _ ⊢ m : ?C ⊗ B |- _ =>
      pose proof (algo_ne_unique_ty _ _ _ _ _ hm h) as e ;
      inversion e ; subst ; clear e
    end.
    destruct IH as (hn & IH). 1: assumption.
    split.
    + econstructor. eassumption.
    + eapply conv_pi2. eassumption.
  - (* recursor *)
    intros Γ A m n a v1 b v2 hm IHm ha IHa hb IHb ht.
    inversion ht. subst.
    destruct IHm as (hn & IHm). 1: assumption.
    destruct IHa as (hv1 & IHa). 1: assumption.
    destruct IHb as (hv2 & IHb). 1: assumption.
    split.
    + constructor. all: assumption.
    + eapply rst_trans. 2: eapply rst_trans.
      * apply conv_rec_n. all: eassumption.
      * apply conv_rec_a. 3: eassumption. 2: assumption.
        apply neutral_typing. assumption.
      * apply conv_rec_b. 3: eassumption.
        -- apply neutral_typing. assumption.
        -- apply long_nf_typing. assumption.
Qed.

Corollary algo_sound Γ t v A :
  Γ ⊢ t : A →
  Γ ⊢ t ↘ v : A →
  Γ ⊢nf v : A ∧ Γ ⊢ t =βη v : A.
Proof.
  intros ht h. eapply algo_sound_mut. all: eassumption.
Qed.

(** ** Algebraic normalisation implies algorithmic normalisation
    (Corollary 12.4) *)

Corollary algo_total :
  (∀ Γ t A, Γ ⊢ t : A → ∃ u, Γ ⊢nf u : A ∧ Γ ⊢ t =βη u : A) →
  ∀ Γ t A,
    Γ ⊢ t : A →
    ∃ v,
      Γ ⊢ t ↘ v : A ∧
      (∀ v', Γ ⊢ t ↘ v' : A → v' = v) ∧
      Γ ⊢nf v : A ∧ Γ ⊢ t =βη v : A ∧
      (∀ u, Γ ⊢nf u : A → Γ ⊢ t =βη u : A → u = v).
Proof.
  intros hnorm Γ t A ht.
  destruct (hnorm Γ t A ht) as (u & hu & htu).
  assert (huniq : ∀ u', Γ ⊢nf u' : A → Γ ⊢ t =βη u' : A → u' = u).
  { intros u' hu' htu'. eapply long_nf_unique. 1,2: eassumption.
    eapply rst_trans.
    - apply rst_sym. eassumption.
    - assumption. }
  exists u. split. 2: split. 3: split. 4: split.
  - apply algo_complete. all: assumption.
  - intros v' hv'. apply algo_sound in hv' as (hv' & htv'). 2: assumption.
    apply huniq. all: assumption.
  - assumption.
  - assumption.
  - assumption.
Qed.
