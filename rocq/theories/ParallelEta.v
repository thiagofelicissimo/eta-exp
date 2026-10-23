From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction ParallelBeta.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * Iterated η-expansion

  [eta_n A n t] is [ηⁿ(t)]. Since [eta_exp A] is the identity when [A] is
  not negative, [eta_n A n t] is always defined, and it is [t] when [A] is
  a base type or [tNat]. *)

Definition eta_n (A : ty) (n : nat) (t : term) : term :=
  Nat.iter n (eta_exp A) t.

Lemma eta_n_S A n t :
  eta_n A (S n) t = eta_exp A (eta_n A n t).
Proof.
  reflexivity.
Qed.

Lemma eta_n_add A n m t :
  eta_n A m (eta_n A n t) = eta_n A (m + n) t.
Proof.
  induction m.
  - reflexivity.
  - cbn. f_equal. assumption.
Qed.

Lemma eta_exp_not_negative A t :
  ¬ negative A →
  eta_exp A t = t.
Proof.
  intros h. destruct A. all: try reflexivity.
  all: exfalso. all: apply h. all: constructor.
Qed.

Lemma eta_n_not_negative A n t :
  ¬ negative A →
  eta_n A n t = t.
Proof.
  intros h. induction n.
  - reflexivity.
  - rewrite eta_n_S, IHn. apply eta_exp_not_negative. assumption.
Qed.

Lemma eta_exp_ren A ρ t :
  ρ ⋅ eta_exp A t = eta_exp A (ρ ⋅ t).
Proof.
  destruct A. all: cbn. all: try reflexivity.
  rasimpl. reflexivity.
Qed.

Lemma eta_exp_subst A σ t :
  (eta_exp A t) <[ σ ] = eta_exp A (t <[ σ ]).
Proof.
  destruct A. all: cbn. all: try reflexivity.
  rasimpl. reflexivity.
Qed.

Lemma eta_n_ren A n ρ t :
  ρ ⋅ eta_n A n t = eta_n A n (ρ ⋅ t).
Proof.
  induction n.
  - reflexivity.
  - rewrite !eta_n_S, eta_exp_ren, IHn. reflexivity.
Qed.

Lemma eta_n_subst A n σ t :
  (eta_n A n t) <[ σ ] = eta_n A n (t <[ σ ]).
Proof.
  induction n.
  - reflexivity.
  - rewrite !eta_n_S, eta_exp_subst, IHn. reflexivity.
Qed.

Lemma typing_eta_exp' Γ A t :
  Γ ⊢ t : A →
  Γ ⊢ eta_exp A t : A.
Proof.
  intros h. destruct A.
  all: try solve [ apply typing_eta_exp ; [ constructor | assumption ] ].
  all: cbn. all: assumption.
Qed.

Lemma typing_eta_n Γ A n t :
  Γ ⊢ t : A →
  Γ ⊢ eta_n A n t : A.
Proof.
  intros h. induction n.
  - assumption.
  - apply typing_eta_exp'. assumption.
Qed.

(** * Parallel η-expansion

  As [→η], parallel η-expansion is typed. All subterms are reduced in
  parallel, so the rules need no typing premises. The last rule allows
  nested expansions at the same position. *)

Reserved Notation "Γ ⊢ t ⇛η u : A"
  (at level 70, t at level 60, u at level 60, A at level 60).

Inductive pred_eta : ctx → term → term → ty → Prop :=

(** Congruence rules *)

| peta_var Γ x A :
    Γ ∋ x : A →
    Γ ⊢ var x ⇛η var x : A

| peta_lam Γ A B t t' :
    Γ ,, A ⊢ t ⇛η t' : B →
    Γ ⊢ lam A t ⇛η lam A t' : A ⇒ B

| peta_app Γ A B t t' u u' :
    Γ ⊢ t ⇛η t' : A ⇒ B →
    Γ ⊢ u ⇛η u' : A →
    Γ ⊢ app t u ⇛η app t' u' : B

| peta_pair Γ A B t t' u u' :
    Γ ⊢ t ⇛η t' : A →
    Γ ⊢ u ⇛η u' : B →
    Γ ⊢ pair t u ⇛η pair t' u' : A ⊗ B

| peta_pi1 Γ A B t t' :
    Γ ⊢ t ⇛η t' : A ⊗ B →
    Γ ⊢ pi1 t ⇛η pi1 t' : A

| peta_pi2 Γ A B t t' :
    Γ ⊢ t ⇛η t' : A ⊗ B →
    Γ ⊢ pi2 t ⇛η pi2 t' : B

| peta_star Γ :
    Γ ⊢ star ⇛η star : tUnit

| peta_zero Γ :
    Γ ⊢ zero ⇛η zero : tNat

| peta_succ Γ t t' :
    Γ ⊢ t ⇛η t' : tNat →
    Γ ⊢ succ t ⇛η succ t' : tNat

| peta_rec Γ A n n' a a' b b' :
    Γ ⊢ n ⇛η n' : tNat →
    Γ ⊢ a ⇛η a' : A →
    Γ ,, tNat ,, A ⊢ b ⇛η b' : A →
    Γ ⊢ rec A n a b ⇛η rec A n' a' b' : A

(** Expansion *)

| peta_eta Γ A t t' :
    negative A →
    Γ ⊢ t ⇛η t' : A →
    Γ ⊢ t ⇛η eta_exp A t' : A

where "Γ ⊢ t ⇛η u : A" := (pred_eta Γ t u A).

(** ** Basic properties (Lemma 5.2)

  The paper also states that [⇛η] does not create free variables. This is
  not needed here: the paper uses it to choose fresh variables, which de
  Bruijn indices make unnecessary. *)

Lemma pred_eta_refl Γ t A :
  Γ ⊢ t : A →
  Γ ⊢ t ⇛η t : A.
Proof.
  intros h. induction h. all: econstructor. all: eassumption.
Qed.

Theorem pred_eta_typing Γ t u A :
  Γ ⊢ t ⇛η u : A →
  Γ ⊢ t : A ∧ Γ ⊢ u : A.
Proof.
  intros h. induction h.
  all: try solve [ intuition (econstructor ; eauto) ].
  intuition auto. apply typing_eta_exp. all: assumption.
Qed.

Lemma pred_eta_typing_l Γ t u A :
  Γ ⊢ t ⇛η u : A →
  Γ ⊢ t : A.
Proof.
  intros h. apply pred_eta_typing in h. intuition auto.
Qed.

Lemma pred_eta_typing_r Γ t u A :
  Γ ⊢ t ⇛η u : A →
  Γ ⊢ u : A.
Proof.
  intros h. apply pred_eta_typing in h. intuition auto.
Qed.

Lemma red_eta_pred_eta Γ t u A :
  Γ ⊢ t →η u : A →
  Γ ⊢ t ⇛η u : A.
Proof.
  intros h. induction h.
  all: econstructor. all: eauto using pred_eta_refl.
Qed.

(** Congruence of multi-step η-expansion *)

Lemma red_eta_star_typing Γ t u A :
  Γ ⊢ t : A →
  Γ ⊢ t →η* u : A →
  Γ ⊢ u : A.
Proof.
  intros ht h. induction h.
  - eapply red_eta_typing. eassumption.
  - assumption.
  - eauto.
Qed.

Lemma red_eta_star_ctx Γ Δ A B (f : term → term) t t' :
  (∀ t t', Γ ⊢ t →η t' : A → Δ ⊢ f t →η f t' : B) →
  Γ ⊢ t →η* t' : A →
  Δ ⊢ f t →η* f t' : B.
Proof.
  intros hf h. induction h.
  - apply rt_step. eauto.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Ltac red_eta_star_ctx f :=
  eapply (red_eta_star_ctx _ _ _ _ f) ;
  [ intros ; econstructor ; eassumption | ].

Theorem pred_eta_red_eta_star Γ t u A :
  Γ ⊢ t ⇛η u : A →
  Γ ⊢ t →η* u : A.
Proof.
  intros h. induction h.
  all: try solve [ apply rt_refl ].
  all: repeat match goal with
  | h : _ ⊢ _ ⇛η _ : _ |- _ =>
    pose proof (pred_eta_typing _ _ _ _ h) as [? ?] ; clear h
  end.
  - red_eta_star_ctx (lam A). eassumption.
  - eapply rt_trans.
    + red_eta_star_ctx (λ t, app t u). eassumption.
    + red_eta_star_ctx (app t'). eassumption.
  - eapply rt_trans.
    + red_eta_star_ctx (λ t, pair t u). eassumption.
    + red_eta_star_ctx (pair t'). eassumption.
  - red_eta_star_ctx pi1. eassumption.
  - red_eta_star_ctx pi2. eassumption.
  - red_eta_star_ctx succ. eassumption.
  - eapply rt_trans. 2: eapply rt_trans.
    + red_eta_star_ctx (λ n, rec A n a b). eassumption.
    + red_eta_star_ctx (λ a, rec A n' a b). eassumption.
    + red_eta_star_ctx (rec A n' a'). eassumption.
  - eapply rt_trans.
    + eassumption.
    + apply rt_step. constructor. all: assumption.
Qed.

(** ** Renaming and substitution (Lemma 5.5) *)

Theorem pred_eta_ren Γ Δ ρ t t' A :
  Γ ⊢ t ⇛η t' : A →
  ren_typing Δ ρ Γ →
  Δ ⊢ ρ ⋅ t ⇛η ρ ⋅ t' : A.
Proof.
  intros h. induction h in Δ, ρ |- *.
  all: intros hρ.
  all: try solve [ cbn ; econstructor ; eauto using ren_typing_up ].
  rewrite eta_exp_ren. constructor. 1: assumption.
  eauto.
Qed.

Corollary pred_eta_shift Γ t t' A B :
  Γ ⊢ t ⇛η t' : A →
  Γ ,, B ⊢ S ⋅ t ⇛η S ⋅ t' : A.
Proof.
  intros h. eapply pred_eta_ren. 1: eassumption.
  apply ren_typing_shift.
Qed.

Definition pred_eta_subst_rel (Δ : ctx) (σ τ : nat → term) (Γ : ctx) :=
  ∀ x A, Γ ∋ x : A → Δ ⊢ σ x ⇛η τ x : A.

Lemma pred_eta_subst_up Δ σ τ Γ A :
  pred_eta_subst_rel Δ σ τ Γ →
  pred_eta_subst_rel (Δ ,, A) (up_term_term σ) (up_term_term τ) (Γ ,, A).
Proof.
  intros h [| x] B hx.
  - constructor. exact hx.
  - cbn. unfold funcomp. apply pred_eta_shift. apply h. exact hx.
Qed.

Theorem pred_eta_subst Γ Δ σ τ t t' A :
  Γ ⊢ t ⇛η t' : A →
  pred_eta_subst_rel Δ σ τ Γ →
  Δ ⊢ t <[ σ ] ⇛η t' <[ τ ] : A.
Proof.
  intros h. induction h in Δ, σ, τ |- *.
  all: intros hσ.
  all: try solve [ cbn ; econstructor ; eauto using pred_eta_subst_up ].
  - cbn. apply hσ. assumption.
  - rewrite eta_exp_subst. constructor. 1: assumption.
    eauto.
Qed.

Corollary pred_eta_subst_one Γ t t' u u' A B :
  Γ ,, A ⊢ t ⇛η t' : B →
  Γ ⊢ u ⇛η u' : A →
  Γ ⊢ t <[ u .. ] ⇛η t' <[ u' .. ] : B.
Proof.
  intros ht hu. eapply pred_eta_subst. 1: eassumption.
  intros [| x] C hx.
  - cbn in hx. inversion hx. subst. assumption.
  - constructor. exact hx.
Qed.

Corollary pred_eta_subst_two Γ t t' u u' v v' A B C :
  Γ ,, B ,, A ⊢ t ⇛η t' : C →
  Γ ⊢ u ⇛η u' : B →
  Γ ⊢ v ⇛η v' : A →
  Γ ⊢ t <[ scons v (u ..) ] ⇛η t' <[ scons v' (u' ..) ] : C.
Proof.
  intros ht hu hv. eapply pred_eta_subst. 1: eassumption.
  intros [| [| x]] D hx.
  - cbn in hx. inversion hx. subst. assumption.
  - cbn in hx. inversion hx. subst. assumption.
  - constructor. exact hx.
Qed.

(** ** Stacking expansions (Lemma 5.3) *)

(** The last rule, extended to non-negative types, where [eta_exp] is the
    identity. *)

Lemma pred_eta_eta_exp Γ t t' A :
  Γ ⊢ t ⇛η t' : A →
  Γ ⊢ t ⇛η eta_exp A t' : A.
Proof.
  intros h. destruct A.
  all: try solve [ constructor ; [ constructor | assumption ] ].
  all: cbn. all: assumption.
Qed.

Lemma pred_eta_eta_n Γ t t' A n :
  Γ ⊢ t ⇛η t' : A →
  Γ ⊢ t ⇛η eta_n A n t' : A.
Proof.
  intros h. induction n.
  - assumption.
  - apply pred_eta_eta_exp. assumption.
Qed.

Lemma pred_eta_eta_exp_cong Γ t t' A :
  Γ ⊢ t ⇛η t' : A →
  Γ ⊢ eta_exp A t ⇛η eta_exp A t' : A.
Proof.
  intros h. destruct A. all: cbn. all: try assumption.
  - constructor. econstructor.
    + apply pred_eta_shift. eassumption.
    + constructor. reflexivity.
  - econstructor. all: econstructor. all: eassumption.
  - constructor.
Qed.

Lemma pred_eta_eta_n_cong Γ t t' A n :
  Γ ⊢ t ⇛η t' : A →
  Γ ⊢ eta_n A n t ⇛η eta_n A n t' : A.
Proof.
  intros h. induction n.
  - assumption.
  - apply pred_eta_eta_exp_cong. assumption.
Qed.

Lemma pred_beta_eta_exp_cong A t t' :
  t ⇛β t' →
  eta_exp A t ⇛β eta_exp A t'.
Proof.
  intros h. destruct A. all: cbn. all: try assumption.
  - constructor. constructor.
    + apply pred_beta_ren. assumption.
    + constructor.
  - constructor. all: constructor. all: assumption.
  - constructor.
Qed.

Lemma pred_beta_eta_n_cong A n t t' :
  t ⇛β t' →
  eta_n A n t ⇛β eta_n A n t'.
Proof.
  intros h. induction n.
  - assumption.
  - apply pred_beta_eta_exp_cong. assumption.
Qed.

(** ** Inversion (Lemma 5.4)

  [pred_eta_cong Γ t c A] means that [c] is obtained from [t] by a
  congruence rule of [⇛η], that is, by one of the rules other than the
  last one. *)

Inductive pred_eta_cong : ctx → term → term → ty → Prop :=

| pcong_var Γ x A :
    Γ ∋ x : A →
    pred_eta_cong Γ (var x) (var x) A

| pcong_lam Γ A B t t' :
    Γ ,, A ⊢ t ⇛η t' : B →
    pred_eta_cong Γ (lam A t) (lam A t') (A ⇒ B)

| pcong_app Γ A B t t' u u' :
    Γ ⊢ t ⇛η t' : A ⇒ B →
    Γ ⊢ u ⇛η u' : A →
    pred_eta_cong Γ (app t u) (app t' u') B

| pcong_pair Γ A B t t' u u' :
    Γ ⊢ t ⇛η t' : A →
    Γ ⊢ u ⇛η u' : B →
    pred_eta_cong Γ (pair t u) (pair t' u') (A ⊗ B)

| pcong_pi1 Γ A B t t' :
    Γ ⊢ t ⇛η t' : A ⊗ B →
    pred_eta_cong Γ (pi1 t) (pi1 t') A

| pcong_pi2 Γ A B t t' :
    Γ ⊢ t ⇛η t' : A ⊗ B →
    pred_eta_cong Γ (pi2 t) (pi2 t') B

| pcong_star Γ :
    pred_eta_cong Γ star star tUnit

| pcong_zero Γ :
    pred_eta_cong Γ zero zero tNat

| pcong_succ Γ t t' :
    Γ ⊢ t ⇛η t' : tNat →
    pred_eta_cong Γ (succ t) (succ t') tNat

| pcong_rec Γ A n n' a a' b b' :
    Γ ⊢ n ⇛η n' : tNat →
    Γ ⊢ a ⇛η a' : A →
    Γ ,, tNat ,, A ⊢ b ⇛η b' : A →
    pred_eta_cong Γ (rec A n a b) (rec A n' a' b') A.

Lemma pred_eta_cong_pred_eta Γ t c A :
  pred_eta_cong Γ t c A →
  Γ ⊢ t ⇛η c : A.
Proof.
  intros h. destruct h. all: econstructor. all: eassumption.
Qed.

Theorem pred_eta_inv Γ t v A :
  Γ ⊢ t ⇛η v : A →
  ∃ n c, pred_eta_cong Γ t c A ∧ v = eta_n A n c.
Proof.
  intros h. induction h.
  all: try solve [ exists 0 ; eexists ; split ; [ econstructor ; eassumption | reflexivity ] ].
  destruct IHh as (n & c & hc & ->).
  exists (S n), c. split.
  - assumption.
  - reflexivity.
Qed.

(** At a base type or at [tNat], there are no expansions at the root. *)

Corollary pred_eta_inv_not_negative Γ t v A :
  ¬ negative A →
  Γ ⊢ t ⇛η v : A →
  pred_eta_cong Γ t v A.
Proof.
  intros hA h. apply pred_eta_inv in h as (n & c & hc & ->).
  rewrite eta_n_not_negative. 2: assumption.
  assumption.
Qed.

Lemma not_negative_nat :
  ¬ negative tNat.
Proof.
  intros h. inversion h.
Qed.

(** ** Diamond property (Proposition 5.6) *)

(** Joining [ηⁿ(c₁)] and [ηᵐ(c₂)] at [ηᵐ⁺ⁿ(c₃)]. *)

Lemma pred_eta_join_eta_n Γ A n m c1 c2 c3 :
  Γ ⊢ c1 ⇛η c3 : A →
  Γ ⊢ c2 ⇛η c3 : A →
  ∃ t3, Γ ⊢ eta_n A n c1 ⇛η t3 : A ∧ Γ ⊢ eta_n A m c2 ⇛η t3 : A.
Proof.
  intros h1 h2. exists (eta_n A m (eta_n A n c3)). split.
  - apply pred_eta_eta_n. apply pred_eta_eta_n_cong. assumption.
  - apply pred_eta_eta_n_cong. apply pred_eta_eta_n. assumption.
Qed.

(** Uniqueness of types, for the source of two parallel expansions. *)

Lemma pred_eta_unique_ty Γ t t1 t2 A B :
  Γ ⊢ t ⇛η t1 : A →
  Γ ⊢ t ⇛η t2 : B →
  A = B.
Proof.
  intros h1 h2. eapply typing_unique.
  all: eapply pred_eta_typing_l. all: eassumption.
Qed.

(** Applies the induction hypothesis [IH] to two different expansions of
    the same term. *)

Ltac pred_eta_join IH t3 :=
  match goal with
  | h : ?Γ ⊢ ?s ⇛η ?a : ?A, h' : ?Γ ⊢ ?s ⇛η ?b : ?A |- _ =>
    assert_fails (constr_eq a b) ;
    destruct (IH _ _ _ _ h h') as (t3 & ? & ?)
  end.

(** Identifies the types of two expansions of the same term. *)

Ltac pred_eta_unify_ty :=
  repeat match goal with
  | h : ?Γ ⊢ ?s ⇛η _ : ?A, h' : ?Γ ⊢ ?s ⇛η _ : ?B |- _ =>
    assert_fails (constr_eq A B) ;
    let e := fresh "e" in
    pose proof (pred_eta_unique_ty _ _ _ _ _ _ h h') as e ;
    inversion e ; subst ; try clear e
  end.

Theorem pred_eta_diamond Γ t t1 t2 A :
  Γ ⊢ t ⇛η t1 : A →
  Γ ⊢ t ⇛η t2 : A →
  ∃ t3, Γ ⊢ t1 ⇛η t3 : A ∧ Γ ⊢ t2 ⇛η t3 : A.
Proof.
  intros h1 h2.
  induction t in Γ, A, t1, t2, h1, h2 |- *.
  all: apply pred_eta_inv in h1 as (k1 & c1 & hc1 & ->).
  all: apply pred_eta_inv in h2 as (k2 & c2 & hc2 & ->).
  all: enough (∃ c3, Γ ⊢ c1 ⇛η c3 : A ∧ Γ ⊢ c2 ⇛η c3 : A)
    as (c3 & ? & ?) by (eapply pred_eta_join_eta_n ; eassumption).
  all: inversion hc1 ; subst.
  all: inversion hc2 ; subst.
  all: pred_eta_unify_ty.
  - (* variable *)
    eexists. split. all: constructor. all: assumption.
  - (* abstraction *)
    pred_eta_join IHt j1.
    exists (lam t j1). split. all: constructor. all: assumption.
  - (* application *)
    pred_eta_join IHt1 j1.
    pred_eta_join IHt2 j2.
    exists (app j1 j2). split. all: econstructor. all: eassumption.
  - (* pair *)
    pred_eta_join IHt1 j1.
    pred_eta_join IHt2 j2.
    exists (pair j1 j2). split. all: econstructor. all: eassumption.
  - (* first projection *)
    pred_eta_join IHt j1.
    exists (pi1 j1). split. all: econstructor. all: eassumption.
  - (* second projection *)
    pred_eta_join IHt j1.
    exists (pi2 j1). split. all: econstructor. all: eassumption.
  - (* unit *)
    exists star. split. all: constructor.
  - (* zero *)
    exists zero. split. all: constructor.
  - (* successor *)
    pred_eta_join IHt j1.
    exists (succ j1). split. all: econstructor. all: eassumption.
  - (* recursor *)
    pred_eta_join IHt1 j1.
    pred_eta_join IHt2 j2.
    pred_eta_join IHt3 j3.
    exists (rec A j1 j2 j3). split. all: econstructor. all: eassumption.
Qed.
