From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators Operators_Properties Lia Wf_nat Arith.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction ParallelBeta Postponement.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * Weak head factorisation (Section 12)

  This section only concerns β-reduction, and is untyped. The normalisation
  of leftmost-outermost reduction, which follows from the factorisation
  (Remark 12.10), is not needed and not formalised. *)

(** ** Occurrence counts

  [occ e t] is the number of free occurrences of variables in [t], where
  each occurrence of [x] is weighted by [e x]. The paper's [#ₓ(t)] is the
  case where [e] is [1] at [x] and [0] elsewhere; we use weights so that
  counts can be pushed under binders. *)

Fixpoint occ (e : nat → nat) (t : term) : nat :=
  match t with
  | var x => e x
  | lam A t => occ (scons 0 e) t
  | app t u | pair t u => occ e t + occ e u
  | pi1 t | pi2 t | succ t => occ e t
  | star | zero => 0
  | rec A n a b => occ e n + occ e a + occ (scons 0 (scons 0 e)) b
  end.

(** The number of free occurrences of [var 0]. *)

Definition occ0 (t : term) : nat :=
  occ (scons 1 (λ _, 0)) t.

Lemma occ_ext e e' t :
  (∀ x, e x = e' x) →
  occ e t = occ e' t.
Proof.
  intros h. induction t in e, e', h |- *.
  all: cbn.
  - apply h.
  - apply IHt. intros []. all: cbn. all: auto.
  - rewrite (IHt1 e e' h), (IHt2 e e' h). reflexivity.
  - rewrite (IHt1 e e' h), (IHt2 e e' h). reflexivity.
  - apply IHt. assumption.
  - apply IHt. assumption.
  - reflexivity.
  - reflexivity.
  - apply IHt. assumption.
  - rewrite (IHt1 e e' h), (IHt2 e e' h). f_equal.
    apply IHt3. intros [| []]. all: cbn. all: auto.
Qed.

Lemma occ_ren e ρ t :
  occ e (ρ ⋅ t) = occ (λ x, e (ρ x)) t.
Proof.
  induction t in e, ρ |- *.
  all: cbn.
  all: rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3.
  all: try reflexivity.
  all: try match goal with |- _ + _ = _ + _ => f_equal end.
  all: apply occ_ext. all: intros [| []]. all: reflexivity.
Qed.

Lemma occ_subst e σ t :
  occ e (t <[ σ ]) = occ (λ x, occ e (σ x)) t.
Proof.
  induction t in e, σ |- *.
  all: cbn.
  all: rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3.
  all: try reflexivity.
  all: try match goal with |- _ + _ = _ + _ => f_equal end.
  all: apply occ_ext. all: intros [| [| x]]. all: try reflexivity.
  all: cbn. all: unfold funcomp. all: rewrite ?occ_ren. all: try reflexivity.
  all: apply occ_ext. all: reflexivity.
Qed.

Lemma occ_add e1 e2 t :
  occ (λ x, e1 x + e2 x) t = occ e1 t + occ e2 t.
Proof.
  induction t in e1, e2 |- *.
  all: cbn.
  all: try solve [ rewrite ?IHt, ?IHt1, ?IHt2 ; lia ].
  - rewrite <- IHt. apply occ_ext. intros []. all: reflexivity.
  - rewrite IHt1, IHt2.
    rewrite (occ_ext _ (λ x, scons 0 (scons 0 e1) x + scons 0 (scons 0 e2) x) t4).
    2: intros [| []] ; reflexivity.
    rewrite IHt3. lia.
Qed.

Lemma occ_mul c e t :
  occ (λ x, c * e x) t = c * occ e t.
Proof.
  induction t in e |- *.
  all: cbn.
  all: try solve [ rewrite ?IHt, ?IHt1, ?IHt2 ; lia ].
  - rewrite <- IHt. apply occ_ext. intros []. all: cbn. all: lia.
  - rewrite IHt1, IHt2.
    rewrite (occ_ext _ (λ x, c * scons 0 (scons 0 e) x) t4).
    2: intros [| []] ; cbn ; lia.
    rewrite IHt3. lia.
Qed.

Lemma occ_zero t :
  occ (λ _, 0) t = 0.
Proof.
  exact (occ_mul 0 (λ _, 0) t).
Qed.

Lemma occ_mono e e' t :
  (∀ x, e x ≤ e' x) →
  occ e t ≤ occ e' t.
Proof.
  intros h. induction t in e, e', h |- *.
  all: cbn.
  all: try solve [ eauto ].
  all: try solve [
    repeat match goal with IH : ∀ e e', _ → occ e ?s ≤ occ e' ?s |- _ =>
      specialize (IH e e' h)
    end ; lia ].
  - apply IHt. intros []. all: cbn. all: auto.
  - assert (occ (scons 0 (scons 0 e)) t4 ≤ occ (scons 0 (scons 0 e')) t4).
    { apply IHt3. intros [| []]. all: cbn. all: auto. }
    specialize (IHt1 e e' h). specialize (IHt2 e e' h). lia.
Qed.

Lemma occ_scons a e t :
  occ (scons a e) t = occ (scons 0 e) t + a * occ0 t.
Proof.
  unfold occ0. rewrite <- occ_mul, <- occ_add.
  apply occ_ext. intros []. all: cbn. all: lia.
Qed.

(** Weights of the two variables bound by the step case of a recursor. *)

Definition occ2 (x y : nat) (t : term) : nat :=
  occ (scons x (scons y (λ _, 0))) t.

Lemma occ_scons2 x y e t :
  occ (scons x (scons y e)) t = occ (scons 0 (scons 0 e)) t + occ2 x y t.
Proof.
  unfold occ2. rewrite <- occ_add.
  apply occ_ext. intros [| []]. all: cbn. all: lia.
Qed.

Lemma occ2_mono x y x' y' t :
  x ≤ x' →
  y ≤ y' →
  occ2 x y t ≤ occ2 x' y' t.
Proof.
  intros hx hy. apply occ_mono. intros [| []]. all: cbn. all: lia.
Qed.

Lemma occ0_subst_up σ t :
  occ0 (t <[ up_term_term σ ]) = occ0 t.
Proof.
  unfold occ0. rewrite occ_subst. apply occ_ext.
  intros [| x].
  - reflexivity.
  - cbn. unfold funcomp. rewrite occ_ren. apply occ_zero.
Qed.

Lemma occ0_ren_up ρ t :
  occ0 (upRen_term_term ρ ⋅ t) = occ0 t.
Proof.
  unfold occ0. rewrite occ_ren. apply occ_ext.
  intros []. all: reflexivity.
Qed.

Lemma occ2_subst_up σ x y t :
  occ2 x y (t <[ up_term_term (up_term_term σ) ]) = occ2 x y t.
Proof.
  unfold occ2. rewrite occ_subst. apply occ_ext.
  intros [| [| z]].
  - reflexivity.
  - reflexivity.
  - cbn. unfold funcomp. rewrite !occ_ren. apply occ_zero.
Qed.

Lemma occ2_ren_up ρ x y t :
  occ2 x y (upRen_term_term (upRen_term_term ρ) ⋅ t) = occ2 x y t.
Proof.
  unfold occ2. rewrite occ_ren. apply occ_ext.
  intros [| []]. all: reflexivity.
Qed.

(** ** Parallel β-reduction with sizes

  [t ⇛β u # k] means that there is a derivation of [t ⇛β u] of size [k],
  in the sense of the paper. *)

Reserved Notation "t ⇛β u # k" (at level 70, u at next level, k at next level).

Inductive pbs : term → term → nat → Prop :=

| pbs_var x :
    var x ⇛β var x # 0

| pbs_lam A t t' k :
    t ⇛β t' # k →
    lam A t ⇛β lam A t' # k

| pbs_app t t' u u' k l :
    t ⇛β t' # k →
    u ⇛β u' # l →
    app t u ⇛β app t' u' # k + l

| pbs_pair t t' u u' k l :
    t ⇛β t' # k →
    u ⇛β u' # l →
    pair t u ⇛β pair t' u' # k + l

| pbs_pi1 t t' k :
    t ⇛β t' # k →
    pi1 t ⇛β pi1 t' # k

| pbs_pi2 t t' k :
    t ⇛β t' # k →
    pi2 t ⇛β pi2 t' # k

| pbs_star :
    star ⇛β star # 0

| pbs_zero :
    zero ⇛β zero # 0

| pbs_succ t t' k :
    t ⇛β t' # k →
    succ t ⇛β succ t' # k

| pbs_rec A n n' a a' b b' k l m :
    n ⇛β n' # k →
    a ⇛β a' # l →
    b ⇛β b' # m →
    rec A n a b ⇛β rec A n' a' b' # k + l + m

| pbs_app_lam A t t' u u' k l :
    t ⇛β t' # k →
    u ⇛β u' # l →
    app (lam A t) u ⇛β t' <[ u' .. ] # k + occ0 t' * l + 1

| pbs_pi1_pair t t' u k :
    t ⇛β t' # k →
    pi1 (pair t u) ⇛β t' # k + 1

| pbs_pi2_pair t u u' k :
    u ⇛β u' # k →
    pi2 (pair t u) ⇛β u' # k + 1

| pbs_rec_zero A a a' b k :
    a ⇛β a' # k →
    rec A zero a b ⇛β a' # k + 1

| pbs_rec_succ A n n' a a' b b' k l m :
    n ⇛β n' # k →
    a ⇛β a' # l →
    b ⇛β b' # m →
    rec A (succ n) a b ⇛β b' <[ scons (rec A n' a' b') (n' ..) ]
      # m + occ2 (k + l + m) k b' + 1

where "t ⇛β u # k" := (pbs t u k).

Lemma pbs_app_lam' A t t' u u' k l v j :
  t ⇛β t' # k →
  u ⇛β u' # l →
  v = t' <[ u' .. ] →
  j = k + occ0 t' * l + 1 →
  app (lam A t) u ⇛β v # j.
Proof.
  intros ht hu -> ->. constructor. all: assumption.
Qed.

Lemma pbs_rec_succ' A n n' a a' b b' k l m v j :
  n ⇛β n' # k →
  a ⇛β a' # l →
  b ⇛β b' # m →
  v = b' <[ scons (rec A n' a' b') (n' ..) ] →
  j = m + occ2 (k + l + m) k b' + 1 →
  rec A (succ n) a b ⇛β v # j.
Proof.
  intros hn ha hb -> ->. constructor. all: assumption.
Qed.

Lemma pbs_pred_beta t u k :
  t ⇛β u # k →
  t ⇛β u.
Proof.
  intros h. induction h. all: constructor. all: assumption.
Qed.

Lemma pred_beta_pbs t u :
  t ⇛β u →
  ∃ k, t ⇛β u # k.
Proof.
  intros h. induction h.
  all: repeat match goal with h : ∃ k, _ |- _ => destruct h as [? h] end.
  all: eexists. all: econstructor. all: eassumption.
Qed.

Lemma pbs_ren ρ t u k :
  t ⇛β u # k →
  ρ ⋅ t ⇛β ρ ⋅ u # k.
Proof.
  intros h. induction h in ρ |- *.
  all: try solve [ cbn ; econstructor ; eauto ].
  - cbn. eapply pbs_app_lam'.
    + eauto.
    + eauto.
    + rasimpl. reflexivity.
    + rewrite occ0_ren_up. reflexivity.
  - cbn. eapply pbs_rec_succ'. 1-3: eauto.
    + asimpl. reflexivity.
    + rewrite occ2_ren_up. reflexivity.
Qed.

Lemma occ2_add x y x' y' t :
  occ2 (x + x') (y + y') t = occ2 x y t + occ2 x' y' t.
Proof.
  unfold occ2. rewrite <- occ_add.
  apply occ_ext. intros [| []]. all: cbn. all: lia.
Qed.

Lemma pbs_subst_up2 σ τ e :
  (∀ x, σ x ⇛β τ x # e x) →
  ∀ x, up_term_term (up_term_term σ) x ⇛β up_term_term (up_term_term τ) x
    # scons 0 (scons 0 e) x.
Proof.
  intros hσ [| [| x]].
  - constructor.
  - constructor.
  - cbn. unfold funcomp. apply pbs_ren, pbs_ren, hσ.
Qed.

(** Substitution with size (Lemma 12.4), generalised to substitutions
    related pointwise by derivations of sizes [e x]. *)

Theorem pbs_subst σ τ e t t' k :
  t ⇛β t' # k →
  (∀ x, σ x ⇛β τ x # e x) →
  ∃ k', t <[ σ ] ⇛β t' <[ τ ] # k' ∧ k' ≤ k + occ e t'.
Proof.
  intros h. induction h in σ, τ, e |- *.
  all: intros hσ.
  - (* variable *)
    cbn. eexists. split. 1: apply hσ. lia.
  - (* abstraction *)
    edestruct (IHh (up_term_term σ) (up_term_term τ) (scons 0 e))
      as (k' & d' & hk).
    { intros [| x].
      - constructor.
      - cbn. unfold funcomp. apply pbs_ren. apply hσ. }
    eexists. split.
    + cbn. constructor. eassumption.
    + cbn. assumption.
  - (* application *)
    edestruct IHh1 as (k1 & d1 & hk1). 1: eassumption.
    edestruct IHh2 as (k2 & d2 & hk2). 1: eassumption.
    eexists. split.
    + cbn. constructor. all: eassumption.
    + cbn. lia.
  - (* pair *)
    edestruct IHh1 as (k1 & d1 & hk1). 1: eassumption.
    edestruct IHh2 as (k2 & d2 & hk2). 1: eassumption.
    eexists. split.
    + cbn. constructor. all: eassumption.
    + cbn. lia.
  - (* first projection *)
    edestruct IHh as (k1 & d1 & hk1). 1: eassumption.
    eexists. split.
    + cbn. constructor. eassumption.
    + cbn. lia.
  - (* second projection *)
    edestruct IHh as (k1 & d1 & hk1). 1: eassumption.
    eexists. split.
    + cbn. constructor. eassumption.
    + cbn. lia.
  - (* unit *)
    eexists. split. 1: constructor. lia.
  - (* zero *)
    eexists. split. 1: constructor. lia.
  - (* successor *)
    edestruct IHh as (k1 & d1 & hk1). 1: eassumption.
    eexists. split.
    + cbn. constructor. eassumption.
    + cbn. lia.
  - (* recursor *)
    edestruct IHh1 as (k1 & d1 & hk1). 1: eassumption.
    edestruct IHh2 as (k2 & d2 & hk2). 1: eassumption.
    edestruct (IHh3 _ _ _ (pbs_subst_up2 σ τ e hσ)) as (k3 & d3 & hk3).
    eexists. split.
    + cbn. constructor. all: eassumption.
    + cbn. lia.
  - (* functional β *)
    edestruct (IHh1 (up_term_term σ) (up_term_term τ) (scons 0 e))
      as (k1 & d1 & hk1).
    { intros [| x].
      - constructor.
      - cbn. unfold funcomp. apply pbs_ren. apply hσ. }
    edestruct IHh2 as (k2 & d2 & hk2). 1: eassumption.
    eexists. split.
    + cbn. eapply pbs_app_lam'. 1,2: eassumption.
      * rasimpl. reflexivity.
      * reflexivity.
    + rewrite occ0_subst_up.
      rewrite occ_subst.
      erewrite occ_ext with (e' := scons (occ e u') e).
      2:{ intros []. all: reflexivity. }
      rewrite occ_scons.
      assert (occ0 t' * k2 ≤ occ0 t' * (l + occ e u')) by (apply Nat.mul_le_mono_l ; lia).
      lia.
  - (* first projection β *)
    edestruct IHh as (k1 & d1 & hk1). 1: eassumption.
    eexists. split.
    + cbn. constructor. eassumption.
    + lia.
  - (* second projection β *)
    edestruct IHh as (k1 & d1 & hk1). 1: eassumption.
    eexists. split.
    + cbn. constructor. eassumption.
    + lia.
  - (* zero β *)
    edestruct IHh as (k1 & d1 & hk1). 1: eassumption.
    eexists. split.
    + cbn. constructor. eassumption.
    + lia.
  - (* successor β *)
    edestruct IHh1 as (k1 & d1 & hk1). 1: eassumption.
    edestruct IHh2 as (k2 & d2 & hk2). 1: eassumption.
    edestruct (IHh3 _ _ _ (pbs_subst_up2 σ τ e hσ)) as (k3 & d3 & hk3).
    eexists. split.
    + cbn. eapply pbs_rec_succ'. 1-3: eassumption.
      * asimpl. reflexivity.
      * reflexivity.
    + rewrite occ2_subst_up.
      rewrite occ_subst.
      erewrite occ_ext
        with (e' := scons (occ e (rec A n' a' b')) (scons (occ e n') e)).
      2:{ intros [| []]. all: reflexivity. }
      rewrite occ_scons2.
      assert (occ2 (k1 + k2 + k3) k1 b' ≤
        occ2 (k + l + m + occ e (rec A n' a' b')) (k + occ e n') b')
        by (apply occ2_mono ; cbn ; lia).
      rewrite occ2_add in H.
      cbn in *. lia.
Qed.

Corollary pbs_subst_one t t' u u' k l :
  t ⇛β t' # k →
  u ⇛β u' # l →
  ∃ k', t <[ u .. ] ⇛β t' <[ u' .. ] # k' ∧ k' ≤ k + occ0 t' * l.
Proof.
  intros ht hu.
  edestruct (pbs_subst (u ..) (u' ..) (scons l (λ _, 0)) t t' k ht) as (k' & h & hk).
  { intros [| x].
    - assumption.
    - constructor. }
  exists k'. split. 1: assumption.
  rewrite occ_scons in hk.
  replace (occ (scons 0 (λ _, 0)) t') with 0 in hk.
  - lia.
  - rewrite <- (occ_zero t') at 1. apply occ_ext. intros []. all: reflexivity.
Qed.

(** ** Weak head reduction *)

Reserved Notation "t →w u" (at level 70).

Inductive red_w : term → term → Prop :=

| w_app_lam A t u :
    app (lam A t) u →w t <[ u .. ]

| w_pi1_pair t u :
    pi1 (pair t u) →w t

| w_pi2_pair t u :
    pi2 (pair t u) →w u

| w_app t t' u :
    t →w t' →
    app t u →w app t' u

| w_pi1 t t' :
    t →w t' →
    pi1 t →w pi1 t'

| w_pi2 t t' :
    t →w t' →
    pi2 t →w pi2 t'

| w_rec_zero A a b :
    rec A zero a b →w a

| w_rec_succ A n a b :
    rec A (succ n) a b →w b <[ scons (rec A n a b) (n ..) ]

| w_rec A n n' a b :
    n →w n' →
    rec A n a b →w rec A n' a b

where "t →w u" := (red_w t u).

Notation "t →w* u" := (clos_refl_trans term red_w t u) (at level 70).

(** [→w ⊆ →β] *)

Lemma red_w_red_beta t u :
  t →w u →
  t →β u.
Proof.
  intros h. induction h. all: constructor. all: assumption.
Qed.

Lemma red_w_star_red_beta_star t u :
  t →w* u →
  t →β* u.
Proof.
  intros h. induction h.
  - apply rt_step. apply red_w_red_beta. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma red_w_star_ctx (f : term → term) t t' :
  (∀ t t', t →w t' → f t →w f t') →
  t →w* t' →
  f t →w* f t'.
Proof.
  intros hf h. induction h.
  - apply rt_step. auto.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

(** ** Internal parallel reduction *)

Reserved Notation "t ⇛ι u" (at level 70).

Inductive pred_iota : term → term → Prop :=

| iota_var x :
    var x ⇛ι var x

| iota_star :
    star ⇛ι star

| iota_lam A t t' :
    t ⇛β t' →
    lam A t ⇛ι lam A t'

| iota_pair t t' u u' :
    t ⇛β t' →
    u ⇛β u' →
    pair t u ⇛ι pair t' u'

| iota_app t t' u u' :
    t ⇛ι t' →
    u ⇛β u' →
    app t u ⇛ι app t' u'

| iota_pi1 t t' :
    t ⇛ι t' →
    pi1 t ⇛ι pi1 t'

| iota_pi2 t t' :
    t ⇛ι t' →
    pi2 t ⇛ι pi2 t'

| iota_zero :
    zero ⇛ι zero

| iota_succ t t' :
    t ⇛β t' →
    succ t ⇛ι succ t'

| iota_rec A n n' a a' b b' :
    n ⇛ι n' →
    a ⇛β a' →
    b ⇛β b' →
    rec A n a b ⇛ι rec A n' a' b'

where "t ⇛ι u" := (pred_iota t u).

Notation "t ⇛ι* u" := (clos_refl_trans term pred_iota t u) (at level 70).

(** Lemma 12.3 *)

Lemma pred_iota_pred_beta t u :
  t ⇛ι u →
  t ⇛β u.
Proof.
  intros h. induction h. all: constructor. all: assumption.
Qed.

Lemma pred_iota_star_red_beta_star t u :
  t ⇛ι* u →
  t →β* u.
Proof.
  intros h. induction h.
  - apply pred_beta_red_beta_star, pred_iota_pred_beta. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.


Lemma pred_iota_star_inv_var s x :
  s ⇛ι* var x →
  s = var x.
Proof.
  remember (var x) as u eqn:e. intros h. induction h in e |- *.
  - subst. inversion H. reflexivity.
  - reflexivity.
  - subst. specialize (IHh2 eq_refl). subst. auto.
Qed.

Lemma pred_iota_star_inv_star s :
  s ⇛ι* star →
  s = star.
Proof.
  remember star as u eqn:e. intros h. induction h in e |- *.
  - subst. inversion H. reflexivity.
  - reflexivity.
  - subst. specialize (IHh2 eq_refl). subst. auto.
Qed.

Lemma pred_iota_star_inv_zero s :
  s ⇛ι* zero →
  s = zero.
Proof.
  remember zero as u eqn:e. intros h. induction h in e |- *.
  - subst. inversion H. reflexivity.
  - reflexivity.
  - subst. specialize (IHh2 eq_refl). subst. auto.
Qed.

Lemma pred_iota_star_inv_lam s A u :
  s ⇛ι* lam A u →
  ∃ s', s = lam A s' ∧ s' →β* u.
Proof.
  intros h. remember (lam A u) as v eqn:e. induction h in A, u, e |- *.
  - subst. inversion H. subst. eexists. split. 1: reflexivity.
    apply pred_beta_red_beta_star. assumption.
  - subst. eexists. split. 1: reflexivity. apply rt_refl.
  - subst. destruct (IHh2 _ _ eq_refl) as (s' & -> & g').
    destruct (IHh1 _ _ eq_refl) as (s'' & -> & g'').
    eexists. split. 1: reflexivity.
    eapply rt_trans. all: eassumption.
Qed.

Lemma pred_iota_star_inv_pair s u1 u2 :
  s ⇛ι* pair u1 u2 →
  ∃ s1 s2, s = pair s1 s2 ∧ s1 →β* u1 ∧ s2 →β* u2.
Proof.
  intros h. remember (pair u1 u2) as v eqn:e. induction h in u1, u2, e |- *.
  - subst. inversion H. subst. do 2 eexists. split. 1: reflexivity.
    split. all: apply pred_beta_red_beta_star. all: assumption.
  - subst. do 2 eexists. split. 1: reflexivity. split. all: apply rt_refl.
  - subst. destruct (IHh2 _ _ eq_refl) as (s1 & s2 & -> & g1 & g2).
    destruct (IHh1 _ _ eq_refl) as (s1' & s2' & -> & g1' & g2').
    do 2 eexists. split. 1: reflexivity.
    split. all: eapply rt_trans. all: eassumption.
Qed.

Lemma pred_iota_star_inv_succ s u :
  s ⇛ι* succ u →
  ∃ s', s = succ s' ∧ s' →β* u.
Proof.
  intros h. remember (succ u) as v eqn:e. induction h in u, e |- *.
  - subst. inversion H. subst. eexists. split. 1: reflexivity.
    apply pred_beta_red_beta_star. assumption.
  - subst. eexists. split. 1: reflexivity. apply rt_refl.
  - subst. destruct (IHh2 _ eq_refl) as (s' & -> & g').
    destruct (IHh1 _ eq_refl) as (s'' & -> & g'').
    eexists. split. 1: reflexivity.
    eapply rt_trans. all: eassumption.
Qed.

Lemma pred_iota_star_inv_app s n v :
  s ⇛ι* app n v →
  ∃ m q, s = app m q ∧ m ⇛ι* n ∧ q →β* v.
Proof.
  intros h. remember (app n v) as u eqn:e. induction h in n, v, e |- *.
  - subst. inversion H. subst. do 2 eexists. split. 1: reflexivity.
    split.
    + apply rt_step. assumption.
    + apply pred_beta_red_beta_star. assumption.
  - subst. do 2 eexists. split. 1: reflexivity. split. all: apply rt_refl.
  - subst. destruct (IHh2 _ _ eq_refl) as (m & q & -> & g1 & g2).
    destruct (IHh1 _ _ eq_refl) as (m' & q' & -> & g1' & g2').
    do 2 eexists. split. 1: reflexivity.
    split. all: eapply rt_trans. all: eassumption.
Qed.

Lemma pred_iota_star_inv_pi1 s n :
  s ⇛ι* pi1 n →
  ∃ m, s = pi1 m ∧ m ⇛ι* n.
Proof.
  intros h. remember (pi1 n) as u eqn:e. induction h in n, e |- *.
  - subst. inversion H. subst. eexists. split. 1: reflexivity.
    apply rt_step. assumption.
  - subst. eexists. split. 1: reflexivity. apply rt_refl.
  - subst. destruct (IHh2 _ eq_refl) as (m & -> & g').
    destruct (IHh1 _ eq_refl) as (m' & -> & g'').
    eexists. split. 1: reflexivity.
    eapply rt_trans. all: eassumption.
Qed.

Lemma pred_iota_star_inv_pi2 s n :
  s ⇛ι* pi2 n →
  ∃ m, s = pi2 m ∧ m ⇛ι* n.
Proof.
  intros h. remember (pi2 n) as u eqn:e. induction h in n, e |- *.
  - subst. inversion H. subst. eexists. split. 1: reflexivity.
    apply rt_step. assumption.
  - subst. eexists. split. 1: reflexivity. apply rt_refl.
  - subst. destruct (IHh2 _ eq_refl) as (m & -> & g').
    destruct (IHh1 _ eq_refl) as (m' & -> & g'').
    eexists. split. 1: reflexivity.
    eapply rt_trans. all: eassumption.
Qed.

Lemma pred_iota_star_inv_rec s A n a b :
  s ⇛ι* rec A n a b →
  ∃ m a0 b0, s = rec A m a0 b0 ∧ m ⇛ι* n ∧ a0 →β* a ∧ b0 →β* b.
Proof.
  intros h. remember (rec A n a b) as u eqn:e. induction h in n, a, b, e |- *.
  - subst. inversion H. subst. do 3 eexists. split. 1: reflexivity.
    split. 2: split.
    + apply rt_step. assumption.
    + apply pred_beta_red_beta_star. assumption.
    + apply pred_beta_red_beta_star. assumption.
  - subst. do 3 eexists. split. 1: reflexivity.
    split. 2: split. all: apply rt_refl.
  - subst. destruct (IHh2 _ _ _ eq_refl) as (m & a0 & b0 & -> & g1 & g2 & g3).
    destruct (IHh1 _ _ _ eq_refl) as (m' & a0' & b0' & -> & g1' & g2' & g3').
    do 3 eexists. split. 1: reflexivity.
    split. 2: split. all: eapply rt_trans. all: eassumption.
Qed.

(** ** Factorisation *)

(** Weak head factorisation of [⇛β] (Lemma 12.5), by induction on the size
    of the derivation and then on its height. *)

Lemma w_factorisation_pbs k :
  ∀ t u j,
    t ⇛β u # j →
    j ≤ k →
    ∃ s, t →w* s ∧ s ⇛ι u.
Proof.
  induction k as [k IHk] using lt_wf_ind.
  intros t u j h hj.
  induction h.
  all: try solve [
    eexists ; split ; [ apply rt_refl | constructor ; eauto using pbs_pred_beta ]
  ].
  - (* application *)
    destruct IHh1 as (s1 & hs1 & hs1'). 1: lia.
    exists (app s1 u). split.
    + eapply (red_w_star_ctx (λ t, app t u)). 2: eassumption.
      intros. constructor. assumption.
    + constructor. 1: assumption.
      eapply pbs_pred_beta. eassumption.
  - (* first projection *)
    destruct IHh as (s1 & hs1 & hs1'). 1: lia.
    exists (pi1 s1). split.
    + eapply (red_w_star_ctx pi1). 2: eassumption.
      intros. constructor. assumption.
    + constructor. assumption.
  - (* second projection *)
    destruct IHh as (s1 & hs1 & hs1'). 1: lia.
    exists (pi2 s1). split.
    + eapply (red_w_star_ctx pi2). 2: eassumption.
      intros. constructor. assumption.
    + constructor. assumption.
  - (* recursor *)
    destruct IHh1 as (s1 & hs1 & hs1'). 1: lia.
    exists (rec A s1 a b). split.
    + eapply (red_w_star_ctx (λ n, rec A n a b)). 2: eassumption.
      intros. constructor. assumption.
    + constructor. 1: assumption.
      all: eapply pbs_pred_beta. all: eassumption.
  - (* functional β *)
    destruct (pbs_subst_one _ _ _ _ _ _ h1 h2) as (k' & h' & hk').
    destruct (IHk k' ltac:(lia) _ _ _ h' ltac:(lia)) as (s & hs & hs').
    exists s. split. 2: assumption.
    eapply rt_trans. 2: eassumption.
    apply rt_step. constructor.
  - (* first projection β *)
    destruct (IHk k0 ltac:(lia) _ _ _ h ltac:(lia)) as (s & hs & hs').
    exists s. split. 2: assumption.
    eapply rt_trans. 2: eassumption.
    apply rt_step. constructor.
  - (* second projection β *)
    destruct (IHk k0 ltac:(lia) _ _ _ h ltac:(lia)) as (s & hs & hs').
    exists s. split. 2: assumption.
    eapply rt_trans. 2: eassumption.
    apply rt_step. constructor.
  - (* zero β *)
    destruct (IHk k0 ltac:(lia) _ _ _ h ltac:(lia)) as (s & hs & hs').
    exists s. split. 2: assumption.
    eapply rt_trans. 2: eassumption.
    apply rt_step. constructor.
  - (* successor β *)
    edestruct (pbs_subst (scons (rec A n a b) (n ..)) (scons (rec A n' a' b') (n' ..))
      (scons (k0 + l + m) (scons k0 (λ _, 0))) b b' m)
      as (j' & h' & hj').
    1: assumption.
    { intros [| [| x]].
      - constructor. all: assumption.
      - assumption.
      - constructor. }
    destruct (IHk j' ltac:(unfold occ2 in * ; lia) _ _ _ h' ltac:(lia)) as (s & hs & hs').
    exists s. split. 2: assumption.
    eapply rt_trans. 2: eassumption.
    apply rt_step. constructor.
Qed.

Corollary w_factorisation_pred_beta t u :
  t ⇛β u →
  ∃ s, t →w* s ∧ s ⇛ι u.
Proof.
  intros h. apply pred_beta_pbs in h as (k & h).
  eapply w_factorisation_pbs. 1: eassumption.
  constructor.
Qed.

(** Lemma 12.6 *)

Lemma pred_iota_red_w t s s' :
  t ⇛ι s →
  s →w s' →
  t ⇛β s'.
Proof.
  intros ht hs. induction hs in t, ht |- *.
  all: inversion ht ; subst.
  - (* functional β *)
    match goal with h : _ ⇛ι lam _ _ |- _ => inversion h ; subst end.
    constructor. all: assumption.
  - (* first projection β *)
    match goal with h : _ ⇛ι pair _ _ |- _ => inversion h ; subst end.
    constructor. assumption.
  - (* second projection β *)
    match goal with h : _ ⇛ι pair _ _ |- _ => inversion h ; subst end.
    constructor. assumption.
  - constructor. 1: eauto. assumption.
  - constructor. eauto.
  - constructor. eauto.
  - (* zero β *)
    match goal with h : _ ⇛ι zero |- _ => inversion h ; subst end.
    constructor. assumption.
  - (* successor β *)
    match goal with h : _ ⇛ι succ _ |- _ => inversion h ; subst end.
    constructor. all: assumption.
  - constructor. 1: eauto. all: assumption.
Qed.

(** Lemma 12.7 *)

Lemma pred_iota_red_w_star t a a' :
  t ⇛ι a →
  a →w* a' →
  ∃ t', t →w* t' ∧ t' ⇛ι a'.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h.
  induction h as [| a a1 a' h _ IH] in t, ht |- *.
  - exists t. split. 1: apply rt_refl. assumption.
  - pose proof (pred_iota_red_w _ _ _ ht h) as h1.
    apply w_factorisation_pred_beta in h1 as (t1 & ht1 & ht1').
    destruct (IH _ ht1') as (t' & ht' & ht'').
    exists t'. split. 2: assumption.
    eapply rt_trans. all: eassumption.
Qed.

(** Weak head factorisation (Theorem 12.8) *)

Theorem w_factorisation t u :
  t →β* u →
  ∃ s, t →w* s ∧ s ⇛ι* u.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  induction h as [| t a u h _ (a' & ha' & ha'')].
  - eexists. split. all: apply rt_refl.
  - apply red_beta_pred_beta, w_factorisation_pred_beta in h as (t' & ht' & ht'').
    destruct (pred_iota_red_w_star _ _ _ ht'' ha') as (s & hs & hs').
    exists s. split.
    + eapply rt_trans. all: eassumption.
    + eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
Qed.
