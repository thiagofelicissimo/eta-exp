From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction AbstractRewriting.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * Congruence of multi-step β-reduction *)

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

Ltac red_beta_star_ctx f :=
  eapply (red_beta_star_ctx f) ; [ intros ; constructor ; assumption | ].

Lemma red_beta_star_lam A t t' :
  t →β* t' →
  lam A t →β* lam A t'.
Proof.
  intros h. red_beta_star_ctx (lam A). assumption.
Qed.

Lemma red_beta_star_app t t' u u' :
  t →β* t' →
  u →β* u' →
  app t u →β* app t' u'.
Proof.
  intros ht hu. eapply rt_trans.
  - red_beta_star_ctx (λ t, app t u). eassumption.
  - red_beta_star_ctx (app t'). eassumption.
Qed.

Lemma red_beta_star_pair t t' u u' :
  t →β* t' →
  u →β* u' →
  pair t u →β* pair t' u'.
Proof.
  intros ht hu. eapply rt_trans.
  - red_beta_star_ctx (λ t, pair t u). eassumption.
  - red_beta_star_ctx (pair t'). eassumption.
Qed.

Lemma red_beta_star_pi1 t t' :
  t →β* t' →
  pi1 t →β* pi1 t'.
Proof.
  intros h. red_beta_star_ctx pi1. assumption.
Qed.

Lemma red_beta_star_pi2 t t' :
  t →β* t' →
  pi2 t →β* pi2 t'.
Proof.
  intros h. red_beta_star_ctx pi2. assumption.
Qed.

Lemma red_beta_star_succ t t' :
  t →β* t' →
  succ t →β* succ t'.
Proof.
  intros h. red_beta_star_ctx succ. assumption.
Qed.

Lemma red_beta_star_rec A n n' a a' b b' :
  n →β* n' →
  a →β* a' →
  b →β* b' →
  rec A n a b →β* rec A n' a' b'.
Proof.
  intros hn ha hb. eapply rt_trans. 2: eapply rt_trans.
  - red_beta_star_ctx (λ n, rec A n a b). eassumption.
  - red_beta_star_ctx (λ a, rec A n' a b). eassumption.
  - red_beta_star_ctx (rec A n' a'). eassumption.
Qed.

(** * Parallel β-reduction *)

Reserved Notation "t ⇛β u" (at level 70).

Inductive pred_beta : term → term → Prop :=

(** Congruence rules *)

| pbeta_var x :
    var x ⇛β var x

| pbeta_lam A t t' :
    t ⇛β t' →
    lam A t ⇛β lam A t'

| pbeta_app t t' u u' :
    t ⇛β t' →
    u ⇛β u' →
    app t u ⇛β app t' u'

| pbeta_pair t t' u u' :
    t ⇛β t' →
    u ⇛β u' →
    pair t u ⇛β pair t' u'

| pbeta_pi1 t t' :
    t ⇛β t' →
    pi1 t ⇛β pi1 t'

| pbeta_pi2 t t' :
    t ⇛β t' →
    pi2 t ⇛β pi2 t'

| pbeta_star :
    star ⇛β star

| pbeta_zero :
    zero ⇛β zero

| pbeta_succ t t' :
    t ⇛β t' →
    succ t ⇛β succ t'

| pbeta_rec A n n' a a' b b' :
    n ⇛β n' →
    a ⇛β a' →
    b ⇛β b' →
    rec A n a b ⇛β rec A n' a' b'

(** β rules *)

| pbeta_app_lam A t t' u u' :
    t ⇛β t' →
    u ⇛β u' →
    app (lam A t) u ⇛β t' <[ u' .. ]

| pbeta_pi1_pair t t' u :
    t ⇛β t' →
    pi1 (pair t u) ⇛β t'

| pbeta_pi2_pair t u u' :
    u ⇛β u' →
    pi2 (pair t u) ⇛β u'

| pbeta_rec_zero A a a' b :
    a ⇛β a' →
    rec A zero a b ⇛β a'

| pbeta_rec_succ A n n' a a' b b' :
    n ⇛β n' →
    a ⇛β a' →
    b ⇛β b' →
    rec A (succ n) a b ⇛β b' <[ scons (rec A n' a' b') (n' ..) ]

where "t ⇛β u" := (pred_beta t u).

Lemma pbeta_app_lam' A t t' u u' v :
  t ⇛β t' →
  u ⇛β u' →
  v = t' <[ u' .. ] →
  app (lam A t) u ⇛β v.
Proof.
  intros ht hu ->. constructor. all: assumption.
Qed.

Lemma pbeta_rec_succ' A n n' a a' b b' v :
  n ⇛β n' →
  a ⇛β a' →
  b ⇛β b' →
  v = b' <[ scons (rec A n' a' b') (n' ..) ] →
  rec A (succ n) a b ⇛β v.
Proof.
  intros hn ha hb ->. constructor. all: assumption.
Qed.

(** ** Basic properties (Lemma 5.2) *)

Lemma pred_beta_refl t :
  t ⇛β t.
Proof.
  induction t. all: constructor. all: assumption.
Qed.

Theorem typing_pred_beta Γ t t' A :
  Γ ⊢ t : A →
  t ⇛β t' →
  Γ ⊢ t' : A.
Proof.
  intros ht h. induction h in Γ, A, ht |- *.
  all: inversion ht; subst.
  all: repeat match goal with
  | h : _ ⊢ lam _ _ : _ |- _ => inversion h; subst; clear h
  | h : _ ⊢ pair _ _ : _ |- _ => inversion h; subst; clear h
  | h : _ ⊢ succ _ : _ |- _ => inversion h; subst; clear h
  end.
  all: try solve [ eauto using typing ].
  - eapply typing_subst_one.
    + apply IHh1. eassumption.
    + apply IHh2. assumption.
  - eapply typing_subst_two.
    + apply IHh3. eassumption.
    + apply IHh1. assumption.
    + constructor. all: eauto.
Qed.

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
  - apply red_beta_star_lam. assumption.
  - apply red_beta_star_app. all: assumption.
  - apply red_beta_star_pair. all: assumption.
  - apply red_beta_star_pi1. assumption.
  - apply red_beta_star_pi2. assumption.
  - apply red_beta_star_succ. assumption.
  - apply red_beta_star_rec. all: assumption.
  - eapply rt_trans.
    + apply red_beta_star_app. 2: eassumption.
      apply red_beta_star_lam. eassumption.
    + apply rt_step. constructor.
  - eapply rt_trans.
    + apply red_beta_star_pi1. apply red_beta_star_pair.
      * eassumption.
      * apply rt_refl.
    + apply rt_step. constructor.
  - eapply rt_trans.
    + apply red_beta_star_pi2. apply red_beta_star_pair.
      * apply rt_refl.
      * eassumption.
    + apply rt_step. constructor.
  - eapply rt_trans.
    + apply red_beta_star_rec. 2: eassumption. all: apply rt_refl.
    + apply rt_step. constructor.
  - eapply rt_trans.
    + apply red_beta_star_rec. 1: apply red_beta_star_succ. all: eassumption.
    + apply rt_step. constructor.
Qed.

(** Inversion on introductions *)

Lemma pred_beta_lam_inv A t v :
  lam A t ⇛β v →
  ∃ t', v = lam A t' ∧ t ⇛β t'.
Proof.
  intros h. inversion h. subst. eauto.
Qed.

Lemma pred_beta_pair_inv t u v :
  pair t u ⇛β v →
  ∃ t' u', v = pair t' u' ∧ t ⇛β t' ∧ u ⇛β u'.
Proof.
  intros h. inversion h. subst. eauto.
Qed.

Lemma pred_beta_star_inv v :
  star ⇛β v →
  v = star.
Proof.
  intros h. inversion h. reflexivity.
Qed.

Lemma pred_beta_zero_inv v :
  zero ⇛β v →
  v = zero.
Proof.
  intros h. inversion h. reflexivity.
Qed.

Lemma pred_beta_succ_inv t v :
  succ t ⇛β v →
  ∃ t', v = succ t' ∧ t ⇛β t'.
Proof.
  intros h. inversion h. subst. eauto.
Qed.

(** ** Substitution (Lemma 5.3) *)

Lemma pred_beta_ren ρ t t' :
  t ⇛β t' →
  ρ ⋅ t ⇛β ρ ⋅ t'.
Proof.
  intros h. induction h in ρ |- *.
  all: try solve [ cbn ; constructor ; eauto ].
  - cbn. eapply pbeta_app_lam'. 1,2: eauto.
    rasimpl. reflexivity.
  - cbn. eapply pbeta_rec_succ'. 1-3: eauto.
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
  - cbn. eapply pbeta_app_lam'.
    + eauto using pred_beta_subst_up.
    + eauto.
    + rasimpl. reflexivity.
  - cbn. eapply pbeta_rec_succ'.
    1-3: eauto using pred_beta_subst_up.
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
  t <[ scons v (u ..) ] ⇛β t' <[ scons v' (u' ..) ].
Proof.
  intros ht hu hv. apply pred_beta_subst. 1: assumption.
  intros [| [| x]].
  - assumption.
  - assumption.
  - constructor.
Qed.

(** ** Complete development *)

Fixpoint cd (t : term) : term :=
  match t with
  | var x => var x
  | lam A t => lam A (cd t)
  | app (lam A t) u => (cd t) <[ (cd u) .. ]
  | app t u => app (cd t) (cd u)
  | pair t u => pair (cd t) (cd u)
  | pi1 (pair t u) => cd t
  | pi1 t => pi1 (cd t)
  | pi2 (pair t u) => cd u
  | pi2 t => pi2 (cd t)
  | star => star
  | zero => zero
  | succ t => succ (cd t)
  | rec A zero a b => cd a
  | rec A (succ n) a b => (cd b) <[ scons (rec A (cd n) (cd a) (cd b)) ((cd n) ..) ]
  | rec A n a b => rec A (cd n) (cd a) (cd b)
  end.

(** Triangle property (Lemma 5.5) *)

Theorem triangle t t' :
  t ⇛β t' →
  t' ⇛β cd t.
Proof.
  intros h. induction h.
  all: try solve [ cbn ; first [ assumption | constructor ; assumption ] ].
  - (* application *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    apply pred_beta_lam_inv in h1 as (s' & -> & _).
    apply pred_beta_lam_inv in IHh1 as (s'' & e & hs).
    inversion e. subst.
    cbn. constructor. all: assumption.
  - (* first projection *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    apply pred_beta_pair_inv in h as (? & ? & -> & _).
    apply pred_beta_pair_inv in IHh as (? & ? & e & ? & ?).
    inversion e. subst.
    cbn. constructor. assumption.
  - (* second projection *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    apply pred_beta_pair_inv in h as (? & ? & -> & _).
    apply pred_beta_pair_inv in IHh as (? & ? & e & ? & ?).
    inversion e. subst.
    cbn. constructor. assumption.
  - (* recursor *)
    destruct n.
    all: try solve [ cbn ; constructor ; assumption ].
    + apply pred_beta_zero_inv in h1 as ->.
      cbn. constructor. assumption.
    + apply pred_beta_succ_inv in h1 as (? & -> & _).
      apply pred_beta_succ_inv in IHh1 as (? & e & ?).
      inversion e. subst.
      cbn. constructor. all: assumption.
  - (* functional β *)
    cbn. apply pred_beta_subst_one. all: assumption.
  - (* successor β *)
    cbn. apply pred_beta_subst_two. 1,2: assumption.
    constructor. all: assumption.
Qed.

Corollary pred_beta_cd t :
  t ⇛β cd t.
Proof.
  apply triangle. apply pred_beta_refl.
Qed.

(** ** Diamond property (Proposition 5.6) and confluence of β *)

Theorem pred_beta_diamond :
  diamond pred_beta.
Proof.
  intros t t1 t2 h1 h2.
  exists (cd t). split. all: apply triangle. all: assumption.
Qed.

Corollary red_beta_confluent :
  confluent red_beta.
Proof.
  eapply diamond_confluent with (R := pred_beta).
  - intros t u. apply red_beta_pred_beta.
  - intros t u. apply pred_beta_red_beta_star.
  - apply pred_beta_diamond.
Qed.

(** ** Renaming reflects parallel β-reduction (Lemma 5.7)

  The paper states this for the substitution of a variable for a variable.
  With de Bruijn indices it holds for an arbitrary renaming [ρ]: renaming
  neither creates nor destroys redexes. *)

Lemma ren_term_inv_var ρ s x :
  ρ ⋅ s = var x →
  ∃ y, s = var y ∧ x = ρ y.
Proof.
  destruct s. all: cbn. all: intros e. all: try discriminate.
  inversion e. eauto.
Qed.

Ltac ren_inv :=
  repeat match goal with
  | e : ren_term _ ?s = ?t |- _ =>
    tryif is_var t then fail else (
      destruct s ; cbn in e ; try discriminate ;
      inversion e ; subst ; try clear e
    )
  end.

Theorem pred_beta_ren_reflect ρ s p :
  ρ ⋅ s ⇛β p →
  ∃ s', s ⇛β s' ∧ p = ρ ⋅ s'.
Proof.
  intros h. remember (ρ ⋅ s) as t eqn:e. symmetry in e.
  induction h in ρ, s, e |- *.
  all: ren_inv.
  - (* variable *)
    eexists. split. 1: constructor. reflexivity.
  - (* abstraction *)
    edestruct IHh as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption. reflexivity.
  - (* application *)
    edestruct IHh1 as (? & ? & ->). 1: reflexivity.
    edestruct IHh2 as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption. reflexivity.
  - (* pair *)
    edestruct IHh1 as (? & ? & ->). 1: reflexivity.
    edestruct IHh2 as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption. reflexivity.
  - (* first projection *)
    edestruct IHh as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption. reflexivity.
  - (* second projection *)
    edestruct IHh as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption. reflexivity.
  - (* unit *)
    eexists. split. 1: constructor. reflexivity.
  - (* zero *)
    eexists. split. 1: constructor. reflexivity.
  - (* successor *)
    edestruct IHh as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption. reflexivity.
  - (* recursor *)
    edestruct IHh1 as (? & ? & ->). 1: reflexivity.
    edestruct IHh2 as (? & ? & ->). 1: reflexivity.
    edestruct IHh3 as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption. reflexivity.
  - (* functional β *)
    edestruct IHh1 as (? & ? & ->). 1: reflexivity.
    edestruct IHh2 as (? & ? & ->). 1: reflexivity.
    eexists. split.
    + eapply pbeta_app_lam. all: eassumption.
    + rasimpl. reflexivity.
  - (* first projection β *)
    edestruct IHh as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption. reflexivity.
  - (* second projection β *)
    edestruct IHh as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption. reflexivity.
  - (* zero β *)
    edestruct IHh as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption. reflexivity.
  - (* successor β *)
    edestruct IHh1 as (? & ? & ->). 1: reflexivity.
    edestruct IHh2 as (? & ? & ->). 1: reflexivity.
    edestruct IHh3 as (? & ? & ->). 1: reflexivity.
    eexists. split. 1: constructor ; eassumption.
    asimpl. reflexivity.
Qed.
