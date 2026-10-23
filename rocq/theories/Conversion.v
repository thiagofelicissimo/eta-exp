From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators Operators_Properties.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction AbstractRewriting ParallelEta Confluence.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * Conversion and reduction

  The specification of βη-conversion is the typed equational theory
  [Γ ⊢ t ≡ u : A] of [Typing.v]. Here we relate it to the closure
  [Γ ⊢ t =βη u : A] of βη-reduction, which is the form used in the proofs. *)

(** ** Congruence of the closure of βη-reduction *)

Lemma red_beta_eta_star_eqbe Γ A t u :
  Γ ⊢ t →βη* u : A →
  Γ ⊢ t =βη u : A.
Proof.
  apply clos_rt_clos_rst.
Qed.

Lemma eqbe_typing Γ A t u :
  Γ ⊢ t =βη u : A →
  Γ ⊢ t : A ↔ Γ ⊢ u : A.
Proof.
  intros h. induction h as [t u h | | | ].
  - apply red_beta_eta_typing in h. intuition auto.
  - reflexivity.
  - symmetry. assumption.
  - etransitivity. all: eassumption.
Qed.

Lemma eqbe_ctx (f : term → term) Γ A Δ B t u :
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

Ltac eqbe_step :=
  intros ? ? [? ? ? ? | ? ? ?] ;
  [ apply be_beta ; [ typ | constructor ; assumption ]
  | apply be_eta ; econstructor ; solve [ eassumption | typ ] ].

Lemma eqbe_lam Γ A B t u :
  Γ ,, A ⊢ t =βη u : B →
  Γ ⊢ lam A t =βη lam A u : A ⇒ B.
Proof.
  apply eqbe_ctx. eqbe_step.
Qed.

Lemma eqbe_app_l Γ A B t u q :
  Γ ⊢ q : A →
  Γ ⊢ t =βη u : A ⇒ B →
  Γ ⊢ app t q =βη app u q : B.
Proof.
  intros hq. apply (eqbe_ctx (λ t, app t q)). eqbe_step.
Qed.

Lemma eqbe_app_r Γ A B t q q' :
  Γ ⊢ t : A ⇒ B →
  Γ ⊢ q =βη q' : A →
  Γ ⊢ app t q =βη app t q' : B.
Proof.
  intros ht. apply eqbe_ctx. eqbe_step.
Qed.

Lemma eqbe_pair_l Γ A B t t' u :
  Γ ⊢ u : B →
  Γ ⊢ t =βη t' : A →
  Γ ⊢ pair t u =βη pair t' u : A ⊗ B.
Proof.
  intros hu. apply (eqbe_ctx (λ t, pair t u)). eqbe_step.
Qed.

Lemma eqbe_pair_r Γ A B t u u' :
  Γ ⊢ t : A →
  Γ ⊢ u =βη u' : B →
  Γ ⊢ pair t u =βη pair t u' : A ⊗ B.
Proof.
  intros ht. apply eqbe_ctx. eqbe_step.
Qed.

Lemma eqbe_pi1 Γ A B t u :
  Γ ⊢ t =βη u : A ⊗ B →
  Γ ⊢ pi1 t =βη pi1 u : A.
Proof.
  apply eqbe_ctx. eqbe_step.
Qed.

Lemma eqbe_pi2 Γ A B t u :
  Γ ⊢ t =βη u : A ⊗ B →
  Γ ⊢ pi2 t =βη pi2 u : B.
Proof.
  apply eqbe_ctx. eqbe_step.
Qed.

Lemma eqbe_succ Γ t u :
  Γ ⊢ t =βη u : tNat →
  Γ ⊢ succ t =βη succ u : tNat.
Proof.
  apply eqbe_ctx. eqbe_step.
Qed.

Lemma eqbe_rec_n Γ A n n' a b :
  Γ ⊢ a : A →
  Γ ,, tNat ,, A ⊢ b : A →
  Γ ⊢ n =βη n' : tNat →
  Γ ⊢ rec A n a b =βη rec A n' a b : A.
Proof.
  intros ha hb. apply (eqbe_ctx (λ n, rec A n a b)). eqbe_step.
Qed.

Lemma eqbe_rec_a Γ A n a a' b :
  Γ ⊢ n : tNat →
  Γ ,, tNat ,, A ⊢ b : A →
  Γ ⊢ a =βη a' : A →
  Γ ⊢ rec A n a b =βη rec A n a' b : A.
Proof.
  intros hn hb. apply (eqbe_ctx (λ a, rec A n a b)). eqbe_step.
Qed.

Lemma eqbe_rec_b Γ A n a b b' :
  Γ ⊢ n : tNat →
  Γ ⊢ a : A →
  Γ ,, tNat ,, A ⊢ b =βη b' : A →
  Γ ⊢ rec A n a b =βη rec A n a b' : A.
Proof.
  intros hn ha. apply eqbe_ctx. eqbe_step.
Qed.

Lemma eqbe_eta_arg Γ A B t u :
  Γ ⊢ t =βη u : A ⇒ B →
  Γ ,, A ⊢ app (S ⋅ t) (var 0) =βη app (S ⋅ u) (var 0) : B.
Proof.
  apply (eqbe_ctx (λ t, app (S ⋅ t) (var 0))).
  intros x y [? ? hx hβ | ? ? hη].
  - apply be_beta.
    + econstructor. 1: apply typing_shift ; eassumption.
      constructor. reflexivity.
    + constructor. apply red_beta_ren. assumption.
  - apply be_eta. econstructor.
    + eapply red_eta_ren. 1: eassumption. apply ren_typing_shift.
    + constructor. reflexivity.
Qed.

Lemma red_beta_star_eqbe Γ A t u :
  Γ ⊢ t : A →
  t →β* u →
  Γ ⊢ t =βη u : A.
Proof.
  intros ht h. apply red_beta_eta_star_eqbe.
  apply red_beta_star_red_beta_eta_star. all: assumption.
Qed.

Lemma red_eta_star_eqbe Γ A t u :
  Γ ⊢ t →η* u : A →
  Γ ⊢ t =βη u : A.
Proof.
  intros h. apply red_beta_eta_star_eqbe.
  eapply star_incl. 2: eassumption.
  intros x y hxy. apply be_eta. assumption.
Qed.


(** ** Equivalence of the two notions of conversion *)

Ltac conv_rule :=
  first [
    eapply conv_lam | eapply conv_app | eapply conv_pair | eapply conv_pi1
  | eapply conv_pi2 | eapply conv_succ | eapply conv_rec
  | eapply conv_beta_app | eapply conv_beta_pi1 | eapply conv_beta_pi2
  | eapply conv_beta_rec_zero | eapply conv_beta_rec_succ
  ].

Lemma red_beta_conv Γ t u A :
  Γ ⊢ t : A →
  t →β u →
  Γ ⊢ t ≡ u : A.
Proof.
  intros ht h. induction h in Γ, A, ht |- *.
  all: inversion ht ; subst.
  all: repeat match goal with
  | h : _ ⊢ lam _ _ : _ |- _ => inversion h ; subst ; clear h
  | h : _ ⊢ pair _ _ : _ |- _ => inversion h ; subst ; clear h
  | h : _ ⊢ succ _ : _ |- _ => inversion h ; subst ; clear h
  end.
  all: conv_rule.
  all: eauto using conv_refl.
Qed.

Lemma red_eta_conv Γ t u A :
  Γ ⊢ t →η u : A →
  Γ ⊢ t ≡ u : A.
Proof.
  intros h. induction h.
  1:{ destruct H.
    - apply conv_eta_arr. assumption.
    - apply conv_eta_prod. assumption.
    - apply conv_eta_unit. assumption.
  }
  all: conv_rule.
  all: eauto using conv_refl.
Qed.

Lemma eqbe_conv Γ t u A :
  Γ ⊢ t =βη u : A →
  Γ ⊢ t : A →
  Γ ⊢ t ≡ u : A.
Proof.
  intros h. induction h as [t u [? ? ht hβ | ? ? hη] | t | t u h IH | t u v h1 IH1 h2 IH2].
  all: intros ht'.
  - eapply red_beta_conv. all: eassumption.
  - apply red_eta_conv. assumption.
  - apply conv_refl. assumption.
  - apply conv_sym. apply IH.
    apply (eqbe_typing _ _ _ _ h). assumption.
  - eapply conv_trans.
    + apply IH1. assumption.
    + apply IH2. apply (eqbe_typing _ _ _ _ h1). assumption.
Qed.

Lemma conv_eqbe Γ t u A :
  Γ ⊢ t ≡ u : A →
  Γ ⊢ t =βη u : A.
Proof.
  intros h. induction h.
  all: repeat match goal with
  | h : _ ⊢ _ ≡ _ : _ |- _ =>
    let h1 := fresh "h" in
    let h2 := fresh "h" in
    destruct (conv_typing _ _ _ _ h) as [h1 h2] ; clear h
  end.
  - apply rst_refl.
  - apply rst_sym. assumption.
  - eapply rst_trans. all: eassumption.
  - apply eqbe_lam. assumption.
  - eapply rst_trans.
    + eapply eqbe_app_l. all: eassumption.
    + eapply eqbe_app_r. all: eassumption.
  - eapply rst_trans.
    + eapply eqbe_pair_l. all: eassumption.
    + eapply eqbe_pair_r. all: eassumption.
  - eapply eqbe_pi1. eassumption.
  - eapply eqbe_pi2. eassumption.
  - apply eqbe_succ. assumption.
  - eapply rst_trans. 2: eapply rst_trans.
    + apply eqbe_rec_n. all: eassumption.
    + apply eqbe_rec_a. all: eassumption.
    + apply eqbe_rec_b. all: eassumption.
  - apply rst_step. apply be_beta. 2: constructor.
    econstructor. 1: constructor. all: eassumption.
  - apply rst_step. apply be_beta. 2: constructor.
    econstructor. constructor. all: eassumption.
  - apply rst_step. apply be_beta. 2: constructor.
    econstructor. constructor. all: eassumption.
  - apply rst_step. apply be_beta. 2: constructor.
    constructor. 1: constructor. all: assumption.
  - apply rst_step. apply be_beta. 2: constructor.
    constructor. 1: constructor. all: assumption.
  - apply rst_step. apply be_eta. apply (eta_root Γ (A ⇒ B)). all: constructor + assumption.
  - apply rst_step. apply be_eta. apply (eta_root Γ (A ⊗ B)). all: constructor + assumption.
  - apply rst_step. apply be_eta. apply (eta_root Γ tUnit). all: constructor + assumption.
Qed.

(** βη-conversion is the equivalence closure of βη-reduction, restricted to
    well-typed terms (Lemma 3.3). *)

Theorem conv_iff_eqbe Γ t u A :
  Γ ⊢ t ≡ u : A ↔ Γ ⊢ t : A ∧ Γ ⊢ t =βη u : A.
Proof.
  split.
  - intros h. split.
    + apply (conv_typing _ _ _ _ h).
    + apply conv_eqbe. assumption.
  - intros [ht h]. apply eqbe_conv. all: assumption.
Qed.
