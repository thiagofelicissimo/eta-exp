From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction AbstractRewriting ParallelBeta ParallelEta Commutation.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * Confluence of βη-reduction (Theorem 3.4, proven in Section 9)

  We work with relations on terms of a fixed type [A] in a fixed context
  [Γ]. Parallel β-reduction is untyped, so we restrict it to well-typed
  sources. *)

Section Confluence.

Context (Γ : ctx) (A : ty).

Definition pred_beta_ty (t u : term) : Prop :=
  Γ ⊢ t : A ∧ t ⇛β u.

Definition pred_eta_ty (t u : term) : Prop :=
  Γ ⊢ t ⇛η u : A.

Definition pred_beta_eta := union pred_beta_ty pred_eta_ty.

Lemma pred_beta_ty_diamond :
  diamond pred_beta_ty.
Proof.
  intros t t1 t2 [ht h1] [_ h2].
  destruct (pred_beta_diamond t t1 t2 h1 h2) as (t3 & h3 & h3').
  exists t3. split. all: split. 2,4: assumption.
  all: eapply typing_pred_beta. all: eassumption.
Qed.

Lemma pred_eta_ty_diamond :
  diamond pred_eta_ty.
Proof.
  intros t t1 t2 h1 h2. eapply pred_eta_diamond. all: eassumption.
Qed.

Lemma pred_beta_eta_ty_commute :
  commute pred_beta_ty pred_eta_ty.
Proof.
  intros t t1 t2 [ht h1] h2.
  destruct (commutation Γ t t1 t2 A h1 h2) as (t3 & h3 & h3').
  exists t3. split.
  - assumption.
  - split. 2: assumption.
    eapply pred_eta_typing_r. eassumption.
Qed.

Lemma pred_beta_eta_diamond :
  diamond pred_beta_eta.
Proof.
  apply diamond_union.
  - apply pred_beta_ty_diamond.
  - apply pred_eta_ty_diamond.
  - apply pred_beta_eta_ty_commute.
Qed.

Lemma red_beta_eta_pred_beta_eta :
  inclusion term (red_beta_eta Γ A) pred_beta_eta.
Proof.
  intros t u [ht h | h].
  - left. split. 1: assumption.
    apply red_beta_pred_beta. assumption.
  - right. apply red_eta_pred_eta. assumption.
Qed.

Lemma red_beta_star_red_beta_eta_star t u :
  Γ ⊢ t : A →
  t →β* u →
  Γ ⊢ t →βη* u : A.
Proof.
  intros ht h. induction h.
  - apply rt_step. constructor. all: assumption.
  - apply rt_refl.
  - eapply rt_trans.
    + eauto.
    + apply IHh2. eapply typing_red_beta_star. all: eassumption.
Qed.

Lemma pred_beta_eta_red_beta_eta_star :
  inclusion term pred_beta_eta (clos_refl_trans term (red_beta_eta Γ A)).
Proof.
  intros t u [[ht h] | h].
  - apply red_beta_star_red_beta_eta_star. 1: assumption.
    apply pred_beta_red_beta_star. assumption.
  - apply pred_eta_red_eta_star in h.
    eapply star_incl. 2: eassumption.
    intros ? ? ?. apply be_eta. assumption.
Qed.

Theorem red_beta_eta_confluent :
  confluent (red_beta_eta Γ A).
Proof.
  eapply diamond_confluent.
  - apply red_beta_eta_pred_beta_eta.
  - apply pred_beta_eta_red_beta_eta_star.
  - apply pred_beta_eta_diamond.
Qed.

End Confluence.

(** Theorem 3.4, in the form of the paper. *)

Corollary confluence Γ A t t1 t2 :
  Γ ⊢ t →βη* t1 : A →
  Γ ⊢ t →βη* t2 : A →
  ∃ t3, Γ ⊢ t1 →βη* t3 : A ∧ Γ ⊢ t2 →βη* t3 : A.
Proof.
  intros h1 h2. eapply red_beta_eta_confluent. all: eassumption.
Qed.
