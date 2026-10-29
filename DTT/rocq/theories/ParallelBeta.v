(** * Parallel β-reduction (Section 7) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require ParallelEta.

Module Make (Import L : Levels).

Include ParallelEta.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Congruence of multi-step β-reduction *)

Lemma red_beta_star_ctx (f : term → term) t t' :
  (∀ t t', t →β t' → f t →β f t') →
  t →β* t' →
  f t →β* f t'.
Proof.
  intros hf h. induction h.
  - apply rt_step. eauto.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Ltac rbs f :=
  eapply rt_trans ; [ eapply (red_beta_star_ctx f) ; [ intros ; constructor ; assumption | eassumption ] | ].

Lemma red_beta_star_Pi i j A A' B B' :
  A →β* A' → B →β* B' → Pi i j A B →β* Pi i j A' B'.
Proof.
  intros. rbs (λ x, Pi i j x B). rbs (λ x, Pi i j A' x). apply rt_refl.
Qed.

Lemma red_beta_star_Sigma i j A A' B B' :
  A →β* A' → B →β* B' → Sigma i j A B →β* Sigma i j A' B'.
Proof.
  intros. rbs (λ x, Sigma i j x B). rbs (λ x, Sigma i j A' x). apply rt_refl.
Qed.

Lemma red_beta_star_lam i j A A' B B' t t' :
  A →β* A' → B →β* B' → t →β* t' → lam i j A B t →β* lam i j A' B' t'.
Proof.
  intros. rbs (λ x, lam i j x B t). rbs (λ x, lam i j A' x t). rbs (λ x, lam i j A' B' x).
  apply rt_refl.
Qed.

Lemma red_beta_star_app i j A A' B B' t t' u u' :
  A →β* A' → B →β* B' → t →β* t' → u →β* u' → app i j A B t u →β* app i j A' B' t' u'.
Proof.
  intros. rbs (λ x, app i j x B t u). rbs (λ x, app i j A' x t u).
  rbs (λ x, app i j A' B' x u). rbs (λ x, app i j A' B' t' x). apply rt_refl.
Qed.

Lemma red_beta_star_pair i j A A' B B' a a' b b' :
  A →β* A' → B →β* B' → a →β* a' → b →β* b' → pair i j A B a b →β* pair i j A' B' a' b'.
Proof.
  intros. rbs (λ x, pair i j x B a b). rbs (λ x, pair i j A' x a b).
  rbs (λ x, pair i j A' B' x b). rbs (λ x, pair i j A' B' a' x). apply rt_refl.
Qed.

Lemma red_beta_star_pi1 i j A A' B B' t t' :
  A →β* A' → B →β* B' → t →β* t' → pi1 i j A B t →β* pi1 i j A' B' t'.
Proof.
  intros. rbs (λ x, pi1 i j x B t). rbs (λ x, pi1 i j A' x t). rbs (λ x, pi1 i j A' B' x).
  apply rt_refl.
Qed.

Lemma red_beta_star_pi2 i j A A' B B' t t' :
  A →β* A' → B →β* B' → t →β* t' → pi2 i j A B t →β* pi2 i j A' B' t'.
Proof.
  intros. rbs (λ x, pi2 i j x B t). rbs (λ x, pi2 i j A' x t). rbs (λ x, pi2 i j A' B' x).
  apply rt_refl.
Qed.

Lemma red_beta_star_succ t t' :
  t →β* t' → succ t →β* succ t'.
Proof.
  intros. rbs succ. apply rt_refl.
Qed.

Lemma red_beta_star_rec l P P' t t' a a' b b' :
  P →β* P' → t →β* t' → a →β* a' → b →β* b' → rec l P t a b →β* rec l P' t' a' b'.
Proof.
  intros. rbs (λ x, rec l x t a b). rbs (λ x, rec l P' x a b).
  rbs (λ x, rec l P' t' x b). rbs (λ x, rec l P' t' a' x). apply rt_refl.
Qed.

(** ** Parallel β-reduction (Definition 7.1) *)

Reserved Notation "t ⇛β u" (at level 70).

Inductive pred_beta : term → term → Prop :=

(** Congruence rules *)

| pb_var x : var x ⇛β var x
| pb_sort l : Sort l ⇛β Sort l
| pb_pi i j A A' B B' :
    A ⇛β A' → B ⇛β B' → Pi i j A B ⇛β Pi i j A' B'
| pb_lam i j A A' B B' t t' :
    A ⇛β A' → B ⇛β B' → t ⇛β t' → lam i j A B t ⇛β lam i j A' B' t'
| pb_app i j A A' B B' t t' u u' :
    A ⇛β A' → B ⇛β B' → t ⇛β t' → u ⇛β u' → app i j A B t u ⇛β app i j A' B' t' u'
| pb_sigma i j A A' B B' :
    A ⇛β A' → B ⇛β B' → Sigma i j A B ⇛β Sigma i j A' B'
| pb_pair i j A A' B B' a a' b b' :
    A ⇛β A' → B ⇛β B' → a ⇛β a' → b ⇛β b' → pair i j A B a b ⇛β pair i j A' B' a' b'
| pb_pi1 i j A A' B B' t t' :
    A ⇛β A' → B ⇛β B' → t ⇛β t' → pi1 i j A B t ⇛β pi1 i j A' B' t'
| pb_pi2 i j A A' B B' t t' :
    A ⇛β A' → B ⇛β B' → t ⇛β t' → pi2 i j A B t ⇛β pi2 i j A' B' t'
| pb_unit l : Unit l ⇛β Unit l
| pb_star l : star l ⇛β star l
| pb_nat : Nat ⇛β Nat
| pb_zero : zero ⇛β zero
| pb_succ t t' : t ⇛β t' → succ t ⇛β succ t'
| pb_rec l P P' t t' a a' b b' :
    P ⇛β P' → t ⇛β t' → a ⇛β a' → b ⇛β b' → rec l P t a b ⇛β rec l P' t' a' b'

(** β-rules, which ignore the annotations of the redexes *)

| pb_beta_app i j A B i' j' A' B' t t' u u' :
    t ⇛β t' → u ⇛β u' → app i j A B (lam i' j' A' B' t) u ⇛β t' <[ u' .. ]
| pb_beta_pi1 i j A B i' j' A' B' t1 t1' t2 :
    t1 ⇛β t1' → pi1 i j A B (pair i' j' A' B' t1 t2) ⇛β t1'
| pb_beta_pi2 i j A B i' j' A' B' t1 t2 t2' :
    t2 ⇛β t2' → pi2 i j A B (pair i' j' A' B' t1 t2) ⇛β t2'
| pb_beta_rec_zero l P a a' b :
    a ⇛β a' → rec l P zero a b ⇛β a'
| pb_beta_rec_succ l P P' t t' a a' b b' :
    P ⇛β P' → t ⇛β t' → a ⇛β a' → b ⇛β b' →
    rec l P (succ t) a b ⇛β b' <[ (rec l P' t' a' b') .: t' .. ]

where "t ⇛β u" := (pred_beta t u).

Notation "t ⇛β* u" := (clos_refl_trans term pred_beta t u) (at level 70).

Lemma pb_beta_app' i j A B i' j' A' B' t t' u u' v :
  t ⇛β t' → u ⇛β u' → v = t' <[ u' .. ] →
  app i j A B (lam i' j' A' B' t) u ⇛β v.
Proof.
  intros ?? ->. constructor. all: assumption.
Qed.

Lemma pb_beta_rec_succ' l P P' t t' a a' b b' v :
  P ⇛β P' → t ⇛β t' → a ⇛β a' → b ⇛β b' →
  v = b' <[ (rec l P' t' a' b') .: t' .. ] →
  rec l P (succ t) a b ⇛β v.
Proof.
  intros ???? ->. constructor. all: assumption.
Qed.

(** ** Lemma 7.2 *)

(** Lemma 7.2(1) *)
Lemma pred_beta_refl t :
  t ⇛β t.
Proof.
  induction t. all: constructor. all: assumption.
Qed.

(** Lemma 7.2(2) *)
Lemma red_beta_pred_beta t u :
  t →β u →
  t ⇛β u.
Proof.
  intros h. induction h.
  all: constructor.
  all: first [ assumption | apply pred_beta_refl ].
Qed.

Lemma pred_beta_red_beta_star t u :
  t ⇛β u →
  t →β* u.
Proof.
  intros h. induction h.
  all: try solve [ apply rt_refl ].
  all: try solve [
    first [ apply red_beta_star_Pi | apply red_beta_star_lam | apply red_beta_star_app
          | apply red_beta_star_Sigma | apply red_beta_star_pair | apply red_beta_star_pi1
          | apply red_beta_star_pi2 | apply red_beta_star_succ | apply red_beta_star_rec ] ;
    assumption ].
  - eapply rt_trans.
    + apply red_beta_star_app. 1,2: apply rt_refl. 2: eassumption.
      apply red_beta_star_lam. 1,2: apply rt_refl. eassumption.
    + apply rt_step. constructor.
  - eapply rt_trans.
    + apply red_beta_star_pi1. 1,2: apply rt_refl.
      apply red_beta_star_pair. 1,2,4: apply rt_refl. eassumption.
    + apply rt_step. constructor.
  - eapply rt_trans.
    + apply red_beta_star_pi2. 1,2: apply rt_refl.
      apply red_beta_star_pair. 1,2,3: apply rt_refl. eassumption.
    + apply rt_step. constructor.
  - eapply rt_trans.
    + apply red_beta_star_rec. 1,2,4: apply rt_refl. eassumption.
    + apply rt_step. constructor.
  - eapply rt_trans.
    + apply red_beta_star_rec. 2: apply red_beta_star_succ. all: eassumption.
    + apply rt_step. constructor.
Qed.

Lemma red_beta_star_pred_beta_star t u :
  t →β* u →
  clos_refl_trans term pred_beta t u.
Proof.
  intros h. induction h.
  - apply rt_step. apply red_beta_pred_beta. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma pred_beta_star_red_beta_star t u :
  clos_refl_trans term pred_beta t u →
  t →β* u.
Proof.
  intros h. induction h.
  - apply pred_beta_red_beta_star. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

(** Lemma 7.2(3): inversion on introductions and type formers. *)

Lemma pred_beta_lam_inv i j A B t v :
  lam i j A B t ⇛β v →
  ∃ A' B' t', v = lam i j A' B' t' ∧ A ⇛β A' ∧ B ⇛β B' ∧ t ⇛β t'.
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pred_beta_pair_inv i j A B a b v :
  pair i j A B a b ⇛β v →
  ∃ A' B' a' b', v = pair i j A' B' a' b' ∧ A ⇛β A' ∧ B ⇛β B' ∧ a ⇛β a' ∧ b ⇛β b'.
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pred_beta_pi_inv i j A B v :
  Pi i j A B ⇛β v →
  ∃ A' B', v = Pi i j A' B' ∧ A ⇛β A' ∧ B ⇛β B'.
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pred_beta_sigma_inv i j A B v :
  Sigma i j A B ⇛β v →
  ∃ A' B', v = Sigma i j A' B' ∧ A ⇛β A' ∧ B ⇛β B'.
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pred_beta_succ_inv t v :
  succ t ⇛β v →
  ∃ t', v = succ t' ∧ t ⇛β t'.
Proof.
  intros h. inversion h. subst. eauto.
Qed.

Lemma pred_beta_atom_inv t v :
  t ⇛β v →
  match t with
  | var _ | Sort _ | Unit _ | star _ | Nat | zero => v = t
  | _ => True
  end.
Proof.
  intros h. destruct h. all: reflexivity.
Qed.

(** Lemma 7.2(4): substitution. *)

Lemma pred_beta_ren ρ t t' :
  t ⇛β t' →
  ρ ⋅ t ⇛β ρ ⋅ t'.
Proof.
  intros h. induction h in ρ |- *.
  all: try solve [ cbn ; constructor ; eauto ].
  - cbn. eapply pb_beta_app'. 1,2: eauto.
    rasimpl. reflexivity.
  - cbn. eapply pb_beta_rec_succ'. 1-4: eauto.
    asimpl. reflexivity.
Qed.

Definition pred_beta_subst_rel (σ τ : nat → term) :=
  ∀ x, σ x ⇛β τ x.

Lemma pred_beta_subst_up σ τ :
  pred_beta_subst_rel σ τ →
  pred_beta_subst_rel (up_term_term σ) (up_term_term τ).
Proof.
  intros h [| x].
  - constructor.
  - cbn. unfold funcomp. apply pred_beta_ren. apply h.
Qed.

Theorem pred_beta_subst σ τ t t' :
  t ⇛β t' →
  pred_beta_subst_rel σ τ →
  t <[ σ ] ⇛β t' <[ τ ].
Proof.
  intros h. induction h in σ, τ |- *.
  all: intros hσ.
  all: try solve [ cbn ; constructor ; eauto using pred_beta_subst_up ].
  - cbn. apply hσ.
  - cbn. eapply pb_beta_app'.
    + eauto using pred_beta_subst_up.
    + eauto.
    + rasimpl. reflexivity.
  - cbn. eapply pb_beta_rec_succ'.
    1-4: eauto using pred_beta_subst_up.
    asimpl. reflexivity.
Qed.

Corollary pred_beta_subst_one t t' u u' :
  t ⇛β t' →
  u ⇛β u' →
  t <[ u .. ] ⇛β t' <[ u' .. ].
Proof.
  intros ht hu. apply pred_beta_subst. 1: assumption.
  intros [| x].
  - assumption.
  - constructor.
Qed.

Corollary pred_beta_subst_two t t' u u' v v' :
  t ⇛β t' →
  u ⇛β u' →
  v ⇛β v' →
  t <[ v .: u .. ] ⇛β t' <[ v' .: u' .. ].
Proof.
  intros ht hu hv. apply pred_beta_subst. 1: assumption.
  intros [| [| x]].
  - assumption.
  - assumption.
  - constructor.
Qed.

(** Lemma 7.2(5): stacking. *)

Lemma pred_beta_eta h t t' :
  t ⇛β t' →
  eta_exp h t ⇛β eta_exp h t'.
Proof.
  intros ht. destruct h. all: cbn. all: try assumption.
  all: repeat constructor. all: try apply pred_beta_refl.
  all: try apply pred_beta_ren. all: assumption.
Qed.

Lemma pred_beta_etas H t t' :
  t ⇛β t' →
  etas H t ⇛β etas H t'.
Proof.
  intros ht. induction H. 1: assumption.
  cbn. apply pred_beta_eta. assumption.
Qed.

(** ** Subject reduction (Lemma 7.3) *)

Section SubjectReduction.

Context `{HI : Injectivity}.

(** Inversion of the typing of an abstraction in the principal position of an
  application. *)
Lemma lam_pi_inv Γ i j A B i' j' A' B' s :
  Γ ⊢< lmax i j > lam i' j' A' B' s : Pi i j A B →
  i = i' ∧ j = j' ∧
  Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
  Γ ,, (i , A) ⊢< j > s : B.
Proof.
  intros h. apply type_inv in h. inversion h. subst.
  match goal with
  | e : Γ ⊢< lsucc _ > Pi i j A B ≡ Pi i' j' A' B' : Sort _ |- _ =>
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ e) as (-> & -> & hA & hB)
  end.
  split. 1: reflexivity. split. 1: reflexivity. split. 1: assumption. split. 1: assumption.
  eapply type_conv. 2: (apply conv_sym ; eassumption).
  eapply ty_conv_ext. 1: eassumption. apply conv_sym. assumption.
Qed.

Lemma pair_sigma_inv Γ i j A B i' j' A' B' a b :
  Γ ⊢< lmax i j > pair i' j' A' B' a b : Sigma i j A B →
  i = i' ∧ j = j' ∧
  Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
  Γ ⊢< i > a : A ∧
  Γ ⊢< j > b : B <[ a .. ].
Proof.
  intros h. apply type_inv in h. inversion h. subst.
  match goal with
  | e : Γ ⊢< lsucc _ > Sigma i j A B ≡ Sigma i' j' A' B' : Sort _ |- _ =>
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ e) as (-> & -> & hA & hB)
  end.
  split. 1: reflexivity. split. 1: reflexivity. split. 1: assumption. split. 1: assumption.
  split.
  - eapply type_conv. 1: eassumption. apply conv_sym. assumption.
  - eapply type_conv. 1: eassumption.
    eapply conv_subst1. 1: (apply conv_sym ; eassumption).
    apply conv_refl. eapply type_conv. 1: eassumption. apply conv_sym. assumption.
Qed.

(** Typing of the β-redexes. *)

Lemma app_lam_typing Γ l i j A B i' j' A' B' s u T :
  Γ ⊢< l > app i j A B (lam i' j' A' B' s) u : T →
  l = j ∧
  Γ ,, (i , A) ⊢< j > s : B ∧
  Γ ⊢< i > u : A ∧
  Γ ⊢< lsucc j > T ≡ B <[ u .. ] : Sort j ∧
  Γ ⊢< j > app i j A B (lam i' j' A' B' s) u ≡ s <[ u .. ] : B <[ u .. ].
Proof.
  intros h. apply type_inv in h. inversion h. subst.
  destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA & hB & hs).
  split. 1: reflexivity. split. 1: assumption. split. 1: assumption. split. 1: assumption.
  eapply conv_trans. 2: (eapply conv_beta ; eassumption).
  econstructor. 1-3: eauto using conv_refl. 2: apply conv_refl ; assumption.
  eapply conv_conv.
  - econstructor. 1: eauto using validity_conv_right.
    + apply conv_sym. eassumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + apply conv_refl. eapply ty_conv_ext. 2: eassumption.
      eapply type_conv. 1: eassumption. assumption.
  - apply conv_sym. apply conv_pi'. all: assumption.
Qed.

Lemma pair_conv_annot Γ i j A B A' B' a b :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< i > a : A →
  Γ ⊢< j > b : B <[ a .. ] →
  Γ ⊢< lmax i j > pair i j A' B' a b ≡ pair i j A B a b : Sigma i j A B.
Proof.
  intros hA hB ha hb.
  eapply conv_conv.
  - econstructor. 1: eauto using validity_conv_right.
    + apply conv_sym. eassumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + apply conv_refl. eapply type_conv. 1: eassumption. assumption.
    + apply conv_refl. eapply type_conv. 1: eassumption.
      eapply conv_subst1. 1: eassumption. apply conv_refl. assumption.
  - apply conv_sym. apply conv_sigma'. all: assumption.
Qed.

Lemma pi1_pair_typing Γ l i j A B i' j' A' B' a b T :
  Γ ⊢< l > pi1 i j A B (pair i' j' A' B' a b) : T →
  l = i ∧
  Γ ⊢< i > a : A ∧
  Γ ⊢< lsucc i > T ≡ A : Sort i ∧
  Γ ⊢< i > pi1 i j A B (pair i' j' A' B' a b) ≡ a : A.
Proof.
  intros h. apply type_inv in h. inversion h. subst.
  destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA & hB & ha & hb).
  split. 1: reflexivity. split. 1: assumption. split. 1: assumption.
  eapply conv_trans. 2: (eapply conv_pi1pair ; eassumption).
  econstructor. 1-3: eauto using conv_refl.
  eapply pair_conv_annot. all: assumption.
Qed.

Lemma pi2_pair_typing Γ l i j A B i' j' A' B' a b T :
  Γ ⊢< l > pi2 i j A B (pair i' j' A' B' a b) : T →
  l = j ∧
  Γ ⊢< j > b : B <[ a .. ] ∧
  Γ ⊢< lsucc j > T ≡ B <[ a .. ] : Sort j ∧
  Γ ⊢< j > pi2 i j A B (pair i' j' A' B' a b) ≡ b : B <[ a .. ].
Proof.
  intros h. apply type_inv in h. inversion h. subst.
  destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA & hB & ha & hb).
  assert (hp : Γ ⊢< lmax i j > pair i j A' B' a b ≡ pair i j A B a b : Sigma i j A B).
  { eapply pair_conv_annot. all: assumption. }
  assert (hp1 : Γ ⊢< i > pi1 i j A B (pair i j A' B' a b) ≡ a : A).
  { eapply conv_trans with (u := pi1 i j A B (pair i j A B a b)).
    - econstructor. 1-3: eauto using conv_refl. exact hp.
    - eapply conv_pi1pair. all: assumption. }
  assert (hBB : Γ ⊢< lsucc j > B <[ (pi1 i j A B (pair i j A' B' a b)) .. ] ≡ B <[ a .. ] : Sort j).
  { eapply conv_sort_refl_subst1. all: eassumption. }
  split. 1: reflexivity. split. 1: assumption. split.
  1: eapply conv_trans ; eassumption.
  eapply conv_trans with (u := pi2 i j A B (pair i j A B a b)).
  - eapply conv_conv. 2: eassumption.
    econstructor. 1-3: eauto using conv_refl. exact hp.
  - eapply conv_pi2pair. all: assumption.
Qed.

(** Lemma 7.3 *)
Lemma pred_beta_conv Γ l t t' T :
  Γ ⊢< l > t : T →
  t ⇛β t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht h. induction h in Γ, l, T, ht |- *.
  16:{ destruct (app_lam_typing _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (-> & hs & hu & hT & hc).
       eapply conv_conv. 2: (apply conv_sym ; eassumption).
       eapply conv_trans. 1: eassumption.
       eapply conv_tm_subst1. all: eauto. }
  16:{ destruct (pi1_pair_typing _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (-> & ha & hT & hc).
       eapply conv_conv. 2: (apply conv_sym ; eassumption).
       eapply conv_trans. 1: eassumption. eauto. }
  16:{ destruct (pi2_pair_typing _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (-> & hb & hT & hc).
       eapply conv_conv. 2: (apply conv_sym ; eassumption).
       eapply conv_trans. 1: eassumption. eauto. }
  all: pose proof ht as ht0 ; apply type_inv in ht ; inversion ht ; subst.
  all: try solve [ apply conv_refl ; assumption ].
  all: try solve [ eapply conv_conv ; [ econstructor ; eauto | apply conv_sym ; eassumption ] ].
  - (* first recursor β *)
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_trans.
    + eapply conv_rec_zero. all: assumption.
    + eauto.
  - (* second recursor β *)
    apply type_inv in t_Wt. inversion t_Wt. subst.
    assert (hn : Γ ⊢< lzero > t : Nat) by assumption.
    assert (hP' : Γ ,, (lzero , Nat) ⊢< lsucc l0 > P ≡ P' : Sort l0) by eauto.
    assert (htt : Γ ⊢< lzero > t ≡ t' : Nat) by eauto.
    assert (hrr : Γ ⊢< l0 > rec l0 P t a b ≡ rec l0 P' t' a' b' : P <[ t .. ]).
    { econstructor. all: eauto. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_trans.
    + eapply conv_rec_succ. all: assumption.
    + eapply subst_conv.
      * eauto using validity_ty_ctx.
      * eapply conv_scons_alt. 1: apply substs_one ; exact htt.
        rasimpl. exact hrr.
      * eauto.
      * unfold psucc. asimpl. reflexivity.
Qed.

Lemma pred_beta_typing Γ l t t' T :
  Γ ⊢< l > t : T →
  t ⇛β t' →
  Γ ⊢< l > t' : T.
Proof.
  intros. eapply validity_conv_right. eapply pred_beta_conv. all: eassumption.
Qed.

Lemma pred_beta_star_conv Γ l t t' T :
  Γ ⊢< l > t : T →
  clos_refl_trans term pred_beta t t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht h. apply Operators_Properties.clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - apply conv_refl. assumption.
  - eapply conv_trans.
    + eapply pred_beta_conv. all: eassumption.
    + apply ih. eapply pred_beta_typing. all: eassumption.
Qed.

Lemma red_beta_star_conv Γ l t t' T :
  Γ ⊢< l > t : T →
  t →β* t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros. eapply pred_beta_star_conv. 1: eassumption.
  apply red_beta_star_pred_beta_star. assumption.
Qed.

End SubjectReduction.

(** Typed parallel β-reduction (Section 7): [t ⇛β u] between convertible terms of type
  [T]. *)
Definition tpbeta Γ l t u T : Prop :=
  Γ ⊢< l > t ≡ u : T ∧ t ⇛β u.

Notation "Γ ⊢< l > t ⇛β u : T" := (tpbeta Γ l t u T)
  (at level 50, l, t, u, T at next level).

(** ** Complete developments (Definition 7.4) *)

Fixpoint cd (t : term) : term :=
  match t with
  | var x => var x
  | Sort l => Sort l
  | Pi i j A B => Pi i j (cd A) (cd B)
  | lam i j A B t => lam i j (cd A) (cd B) (cd t)
  | app i j A B (lam _ _ _ _ s) u => (cd s) <[ (cd u) .. ]
  | app i j A B t u => app i j (cd A) (cd B) (cd t) (cd u)
  | Sigma i j A B => Sigma i j (cd A) (cd B)
  | pair i j A B a b => pair i j (cd A) (cd B) (cd a) (cd b)
  | pi1 i j A B (pair _ _ _ _ a b) => cd a
  | pi1 i j A B t => pi1 i j (cd A) (cd B) (cd t)
  | pi2 i j A B (pair _ _ _ _ a b) => cd b
  | pi2 i j A B t => pi2 i j (cd A) (cd B) (cd t)
  | Unit l => Unit l
  | star l => star l
  | Nat => Nat
  | zero => zero
  | succ t => succ (cd t)
  | rec l P zero a b => cd a
  | rec l P (succ n) a b => (cd b) <[ (rec l (cd P) (cd n) (cd a) (cd b)) .: (cd n) .. ]
  | rec l P n a b => rec l (cd P) (cd n) (cd a) (cd b)
  end.

Arguments cd t : simpl nomatch.

(** ** Triangle property (Lemma 7.5) *)

Theorem triangle t t' :
  t ⇛β t' →
  t' ⇛β cd t.
Proof.
  intros h. induction h.
  all: try solve [ cbn ; first [ assumption | constructor ; assumption ] ].
  - (* application *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    apply pred_beta_lam_inv in h3 as (? & ? & s' & -> & _).
    apply pred_beta_lam_inv in IHh3 as (? & ? & s'' & e & _ & _ & hs).
    inversion e. subst.
    cbn. constructor. all: assumption.
  - (* first projection *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    apply pred_beta_pair_inv in h3 as (? & ? & ? & ? & -> & _).
    apply pred_beta_pair_inv in IHh3 as (? & ? & ? & ? & e & _ & _ & ? & ?).
    inversion e. subst.
    cbn. constructor. assumption.
  - (* second projection *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    apply pred_beta_pair_inv in h3 as (? & ? & ? & ? & -> & _).
    apply pred_beta_pair_inv in IHh3 as (? & ? & ? & ? & e & _ & _ & ? & ?).
    inversion e. subst.
    cbn. constructor. assumption.
  - (* recursor *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    + apply pred_beta_atom_inv in h2. cbn in h2. subst.
      cbn. constructor. assumption.
    + apply pred_beta_succ_inv in h2 as (? & -> & _).
      apply pred_beta_succ_inv in IHh2 as (? & e & ?).
      inversion e. subst.
      cbn. constructor. all: assumption.
  - (* functional β *)
    cbn. apply pred_beta_subst_one. all: assumption.
  - (* second recursor β *)
    cbn. apply pred_beta_subst_two. 1,2: assumption.
    constructor. all: assumption.
Qed.

Corollary pred_beta_cd t :
  t ⇛β cd t.
Proof.
  apply triangle. apply pred_beta_refl.
Qed.

(** ** Diamond property (Theorem 7.6) *)

Theorem pred_beta_diamond t t1 t2 :
  t ⇛β t1 →
  t ⇛β t2 →
  ∃ t3, t1 ⇛β t3 ∧ t2 ⇛β t3.
Proof.
  intros h1 h2.
  exists (cd t). split. all: apply triangle. all: assumption.
Qed.

(** Complete developments of negative canonical types are negative canonical types. *)
Lemma is_neg_canonical_cd h :
  is_neg_canonical h →
  is_neg_canonical (cd h) ∧ nlvl (cd h) = nlvl h.
Proof.
  intros []. all: cbn. all: auto.
Qed.

End Make.
