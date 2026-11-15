(** * Weak head factorisation (Section 6)

  This section only concerns β-reduction, and is untyped. It adapts the
  development of the simply typed report: annotations and arguments of type
  formers are treated like the other subterms that are not in weak head
  position. As in the paper, the proof follows the proof of head factorisation of
  Accattoli, Faggian and Guerrieri (APLAS 2019, Section 4), whose indexed parallel
  β-reduction is the size [k] of [t ⇛β u # k]. *)

From Stdlib Require Import Utf8 List Arith Lia Wf_nat Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require ParallelBeta.

Module Make (Import L : Levels).

Include ParallelBeta.Make L.


Import ListNotations.
Import CombineNotations.

Set Default Goal Selector "!".

(** ** Occurrence counts

  [occ e t] is the number of free occurrences of variables in [t], including in its
  annotations, where each occurrence of [x] is weighted by [e x]. The paper's [#ₓ(t)]
  is the case where [e] is [1] at [x] and [0] elsewhere; we use weights so that
  counts can be pushed under binders. *)

Fixpoint occ (e : nat → nat) (t : term) : nat :=
  match t with
  | var x => e x
  | Sort _ | Unit _ | star _ | Nat | zero => 0
  | Pi _ _ A B | Sigma _ _ A B => occ e A + occ (scons 0 e) B
  | lam _ _ A B t => occ e A + occ (scons 0 e) B + occ (scons 0 e) t
  | app _ _ A B t u | pair _ _ A B t u => occ e A + occ (scons 0 e) B + occ e t + occ e u
  | pi1 _ _ A B t | pi2 _ _ A B t => occ e A + occ (scons 0 e) B + occ e t
  | succ t => occ e t
  | rec _ P t a b =>
    occ (scons 0 e) P + occ e t + occ e a + occ (scons 0 (scons 0 e)) b
  end.

(** The number of free occurrences of [var 0]. *)
Definition occ0 (t : term) : nat :=
  occ (scons 1 (λ _, 0)) t.

(** Weights of the two variables bound by the step case of a recursor: [x] for
  [var 0] and [y] for [var 1]. *)
Definition occ2 (x y : nat) (t : term) : nat :=
  occ (scons x (scons y (λ _, 0))) t.

Lemma occ_ext e e' t :
  (∀ x, e x = e' x) →
  occ e t = occ e' t.
Proof.
  intros h. induction t in e, e', h |- *.
  all: cbn.
  all: try apply h.
  all: repeat match goal with |- _ + _ = _ + _ => f_equal end.
  all: try reflexivity.
  all: match goal with IH : ∀ e e', _ → occ e ?s = occ e' ?s |- occ _ ?s = occ _ ?s =>
    apply IH ; intros [| []] ; cbn ; auto end.
Qed.

Lemma occ_ren e ρ t :
  occ e (ρ ⋅ t) = occ (λ x, e (ρ x)) t.
Proof.
  induction t in e, ρ |- *.
  all: cbn.
  all: repeat match goal with IH : ∀ e ρ, occ e (ρ ⋅ ?s) = _ |- context [ occ _ (_ ⋅ ?s) ] =>
    rewrite IH end.
  all: try reflexivity.
  all: repeat match goal with |- _ + _ = _ + _ => f_equal end.
  all: try reflexivity.
  all: apply occ_ext. all: intros [| []]. all: reflexivity.
Qed.

Lemma occ_subst e σ t :
  occ e (t <[ σ ]) = occ (λ x, occ e (σ x)) t.
Proof.
  induction t in e, σ |- *.
  all: cbn.
  all: repeat match goal with IH : ∀ e σ, occ e (?s <[ σ ]) = _ |- context [ occ _ (?s <[ _ ]) ] =>
    rewrite IH end.
  all: try reflexivity.
  all: repeat match goal with |- _ + _ = _ + _ => f_equal end.
  all: try reflexivity.
  all: apply occ_ext. all: intros [| [| x]]. all: try reflexivity.
  all: cbn. all: unfold funcomp. all: rewrite ?occ_ren. all: try reflexivity.
  all: apply occ_ext. all: reflexivity.
Qed.

Lemma occ_add e1 e2 t :
  occ (λ x, e1 x + e2 x) t = occ e1 t + occ e2 t.
Proof.
  induction t in e1, e2 |- *.
  all: cbn.
  all: try reflexivity.
  all: repeat match goal with IH : ∀ e1 e2, occ (λ x, e1 x + e2 x) ?s = _
    |- context [ occ (scons 0 (scons 0 (λ x, ?f1 x + ?f2 x))) ?s ] =>
      rewrite (occ_ext _ (λ x, scons 0 (scons 0 f1) x + scons 0 (scons 0 f2) x) s)
        by (intros [| []] ; reflexivity) ;
      rewrite IH
  end.
  all: repeat match goal with IH : ∀ e1 e2, occ (λ x, e1 x + e2 x) ?s = _
    |- context [ occ (scons 0 (λ x, ?f1 x + ?f2 x)) ?s ] =>
      rewrite (occ_ext _ (λ x, scons 0 f1 x + scons 0 f2 x) s) by (intros [] ; reflexivity) ;
      rewrite IH
  end.
  all: repeat match goal with IH : ∀ e1 e2, occ (λ x, e1 x + e2 x) ?s = _
    |- context [ occ (λ x, _ + _) ?s ] => rewrite IH end.
  all: lia.
Qed.

Lemma occ_mul c e t :
  occ (λ x, c * e x) t = c * occ e t.
Proof.
  induction t in e |- *.
  all: cbn.
  all: try lia.
  all: repeat match goal with IH : ∀ e, occ (λ x, ?c * e x) ?s = _
    |- context [ occ (scons 0 (scons 0 (λ x, ?c * ?f x))) ?s ] =>
      rewrite (occ_ext _ (λ x, c * scons 0 (scons 0 f) x) s)
        by (intros [| []] ; cbn ; lia) ;
      rewrite IH
  end.
  all: repeat match goal with IH : ∀ e, occ (λ x, ?c * e x) ?s = _
    |- context [ occ (scons 0 (λ x, ?c * ?f x)) ?s ] =>
      rewrite (occ_ext _ (λ x, c * scons 0 f x) s) by (intros [] ; cbn ; lia) ;
      rewrite IH
  end.
  all: repeat match goal with IH : ∀ e, occ (λ x, ?c * e x) ?s = _
    |- context [ occ (λ x, ?c * _) ?s ] => rewrite IH end.
  all: lia.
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
  all: try apply h.
  all: try lia.
  all: repeat match goal with
  | h : ∀ x, ?e0 x ≤ ?e1 x, IH : ∀ e e', _ → occ e ?s ≤ occ e' ?s
    |- context [ occ (scons 0 (scons 0 ?e0)) ?s ] =>
    pose proof (IH (scons 0 (scons 0 e0)) (scons 0 (scons 0 e1))
      ltac:(intros [| []] ; cbn ; auto)) ; clear IH
  | h : ∀ x, ?e0 x ≤ ?e1 x, IH : ∀ e e', _ → occ e ?s ≤ occ e' ?s
    |- context [ occ (scons 0 ?e0) ?s ] =>
    pose proof (IH (scons 0 e0) (scons 0 e1) ltac:(intros [] ; cbn ; auto)) ; clear IH
  | h : ∀ x, ?e0 x ≤ ?e1 x, IH : ∀ e e', _ → occ e ?s ≤ occ e' ?s
    |- context [ occ ?e0 ?s ] =>
    pose proof (IH e0 e1 h) ; clear IH
  end.
  all: lia.
Qed.

Lemma occ_scons a e t :
  occ (scons a e) t = occ (scons 0 e) t + a * occ0 t.
Proof.
  unfold occ0. rewrite <- occ_mul, <- occ_add.
  apply occ_ext. intros []. all: cbn. all: lia.
Qed.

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

Lemma occ2_add x y x' y' t :
  occ2 (x + x') (y + y') t = occ2 x y t + occ2 x' y' t.
Proof.
  unfold occ2. rewrite <- occ_add.
  apply occ_ext. intros [| []]. all: cbn. all: lia.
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

  [t ⇛β u # k] means that there is a derivation of [t ⇛β u] of size [k], in the sense
  of Section 6.2. *)

Reserved Notation "t ⇛β u # k" (at level 70, u at next level, k at next level).

Inductive pbs : term → term → nat → Prop :=

| pbs_var x : var x ⇛β var x # 0
| pbs_sort l : Sort l ⇛β Sort l # 0
| pbs_pi i j A A' B B' k1 k2 :
    A ⇛β A' # k1 → B ⇛β B' # k2 → Pi i j A B ⇛β Pi i j A' B' # k1 + k2
| pbs_lam i j A A' B B' t t' k1 k2 k3 :
    A ⇛β A' # k1 → B ⇛β B' # k2 → t ⇛β t' # k3 →
    lam i j A B t ⇛β lam i j A' B' t' # k1 + k2 + k3
| pbs_app i j A A' B B' t t' u u' k1 k2 k3 k4 :
    A ⇛β A' # k1 → B ⇛β B' # k2 → t ⇛β t' # k3 → u ⇛β u' # k4 →
    app i j A B t u ⇛β app i j A' B' t' u' # k1 + k2 + k3 + k4
| pbs_sigma i j A A' B B' k1 k2 :
    A ⇛β A' # k1 → B ⇛β B' # k2 → Sigma i j A B ⇛β Sigma i j A' B' # k1 + k2
| pbs_pair i j A A' B B' a a' b b' k1 k2 k3 k4 :
    A ⇛β A' # k1 → B ⇛β B' # k2 → a ⇛β a' # k3 → b ⇛β b' # k4 →
    pair i j A B a b ⇛β pair i j A' B' a' b' # k1 + k2 + k3 + k4
| pbs_pi1 i j A A' B B' t t' k1 k2 k3 :
    A ⇛β A' # k1 → B ⇛β B' # k2 → t ⇛β t' # k3 →
    pi1 i j A B t ⇛β pi1 i j A' B' t' # k1 + k2 + k3
| pbs_pi2 i j A A' B B' t t' k1 k2 k3 :
    A ⇛β A' # k1 → B ⇛β B' # k2 → t ⇛β t' # k3 →
    pi2 i j A B t ⇛β pi2 i j A' B' t' # k1 + k2 + k3
| pbs_unit l : Unit l ⇛β Unit l # 0
| pbs_star l : star l ⇛β star l # 0
| pbs_nat : Nat ⇛β Nat # 0
| pbs_zero : zero ⇛β zero # 0
| pbs_succ t t' k : t ⇛β t' # k → succ t ⇛β succ t' # k
| pbs_rec l P P' t t' a a' b b' k1 k2 k3 k4 :
    P ⇛β P' # k1 → t ⇛β t' # k2 → a ⇛β a' # k3 → b ⇛β b' # k4 →
    rec l P t a b ⇛β rec l P' t' a' b' # k1 + k2 + k3 + k4

| pbs_beta_app i j A B i' j' A' B' t t' u u' k1 k2 :
    t ⇛β t' # k1 → u ⇛β u' # k2 →
    app i j A B (lam i' j' A' B' t) u ⇛β t' <[ u' .. ] # k1 + occ0 t' * k2 + 1
| pbs_beta_pi1 i j A B i' j' A' B' t1 t1' t2 k :
    t1 ⇛β t1' # k → pi1 i j A B (pair i' j' A' B' t1 t2) ⇛β t1' # k + 1
| pbs_beta_pi2 i j A B i' j' A' B' t1 t2 t2' k :
    t2 ⇛β t2' # k → pi2 i j A B (pair i' j' A' B' t1 t2) ⇛β t2' # k + 1
| pbs_beta_rec_zero l P a a' b k :
    a ⇛β a' # k → rec l P zero a b ⇛β a' # k + 1
| pbs_beta_rec_succ l P P' t t' a a' b b' k0 k1 k2 k3 :
    P ⇛β P' # k0 → t ⇛β t' # k1 → a ⇛β a' # k2 → b ⇛β b' # k3 →
    rec l P (succ t) a b ⇛β b' <[ (rec l P' t' a' b') .: t' .. ]
      # k3 + occ2 (k0 + k1 + k2 + k3) k1 b' + 1

where "t ⇛β u # k" := (pbs t u k).

Lemma pbs_beta_app' i j A B i' j' A' B' t t' u u' k1 k2 v n :
  t ⇛β t' # k1 → u ⇛β u' # k2 →
  v = t' <[ u' .. ] →
  n = k1 + occ0 t' * k2 + 1 →
  app i j A B (lam i' j' A' B' t) u ⇛β v # n.
Proof.
  intros ?? -> ->. constructor. all: assumption.
Qed.

Lemma pbs_beta_rec_succ' l P P' t t' a a' b b' k0 k1 k2 k3 v n :
  P ⇛β P' # k0 → t ⇛β t' # k1 → a ⇛β a' # k2 → b ⇛β b' # k3 →
  v = b' <[ (rec l P' t' a' b') .: t' .. ] →
  n = k3 + occ2 (k0 + k1 + k2 + k3) k1 b' + 1 →
  rec l P (succ t) a b ⇛β v # n.
Proof.
  intros ???? -> ->. constructor. all: assumption.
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
  - cbn. eapply pbs_beta_app'.
    + eauto.
    + eauto.
    + rasimpl. reflexivity.
    + rewrite occ0_ren_up. reflexivity.
  - cbn. eapply pbs_beta_rec_succ'. 1-4: eauto.
    + asimpl. reflexivity.
    + rewrite occ2_ren_up. reflexivity.
Qed.

Lemma pbs_subst_up σ τ e :
  (∀ x, σ x ⇛β τ x # e x) →
  ∀ x, up_term_term σ x ⇛β up_term_term τ x # scons 0 e x.
Proof.
  intros hσ [| x].
  - constructor.
  - cbn. unfold funcomp. apply pbs_ren. apply hσ.
Qed.

Lemma pbs_subst_up2 σ τ e :
  (∀ x, σ x ⇛β τ x # e x) →
  ∀ x, up_term_term (up_term_term σ) x ⇛β up_term_term (up_term_term τ) x
    # scons 0 (scons 0 e) x.
Proof.
  intros hσ. apply pbs_subst_up. apply pbs_subst_up. assumption.
Qed.

Ltac pbs_ih hσ :=
  repeat match goal with
  | IH : ∀ σ τ e, (∀ x, σ x ⇛β τ x # e x) → ∃ k', ?s <[ σ ] ⇛β _ # k' ∧ _
    |- context [ ?s <[ up_term_term (up_term_term _) ] ] =>
    let k := fresh "k" in let d := fresh "d" in let hk := fresh "hk" in
    destruct (IH _ _ _ (pbs_subst_up2 _ _ _ hσ)) as (k & d & hk) ; clear IH
  | IH : ∀ σ τ e, (∀ x, σ x ⇛β τ x # e x) → ∃ k', ?s <[ σ ] ⇛β _ # k' ∧ _
    |- context [ ?s <[ up_term_term _ ] ] =>
    let k := fresh "k" in let d := fresh "d" in let hk := fresh "hk" in
    destruct (IH _ _ _ (pbs_subst_up _ _ _ hσ)) as (k & d & hk) ; clear IH
  | IH : ∀ σ τ e, (∀ x, σ x ⇛β τ x # e x) → ∃ k', ?s <[ σ ] ⇛β _ # k' ∧ _
    |- context [ ?s <[ _ ] ] =>
    let k := fresh "k" in let d := fresh "d" in let hk := fresh "hk" in
    destruct (IH _ _ _ hσ) as (k & d & hk) ; clear IH
  end.

(** Substitution with size (Lemma 6.3). The sizes of the derivations relating the
  values of the substitutions are given by [e]. *)
Theorem pbs_subst σ τ e t t' k :
  t ⇛β t' # k →
  (∀ x, σ x ⇛β τ x # e x) →
  ∃ k', t <[ σ ] ⇛β t' <[ τ ] # k' ∧ k' ≤ k + occ e t'.
Proof.
  intros h. induction h in σ, τ, e |- *.
  all: intros hσ.
  1:{ cbn. eexists. split. 1: apply hσ. lia. }
  all: try solve [ cbn ; pbs_ih hσ ; eexists ; split ; [ econstructor ; eassumption | cbn ; lia ] ].
  - (* functional β *)
    edestruct (IHh1 (up_term_term σ) (up_term_term τ) (scons 0 e) (pbs_subst_up _ _ _ hσ))
      as (k1' & d1 & hk1).
    edestruct (IHh2 _ _ _ hσ) as (k2' & d2 & hk2).
    eexists. split.
    + cbn. eapply pbs_beta_app'. 1,2: eassumption.
      * rasimpl. reflexivity.
      * reflexivity.
    + rewrite occ0_subst_up.
      rewrite occ_subst.
      erewrite occ_ext with (e' := scons (occ e u') e).
      2:{ intros []. all: reflexivity. }
      rewrite occ_scons.
      assert (occ0 t' * k2' ≤ occ0 t' * (k2 + occ e u')) by (apply Nat.mul_le_mono_l ; lia).
      lia.
  - (* successor β *)
    edestruct (IHh1 _ _ _ (pbs_subst_up _ _ _ hσ)) as (k0' & d0 & hk0).
    edestruct (IHh2 _ _ _ hσ) as (k1' & d1 & hk1).
    edestruct (IHh3 _ _ _ hσ) as (k2' & d2 & hk2).
    edestruct (IHh4 _ _ _ (pbs_subst_up2 _ _ _ hσ)) as (k3' & d3 & hk3).
    eexists. split.
    + cbn. eapply pbs_beta_rec_succ'. 1-4: eassumption.
      * asimpl. reflexivity.
      * reflexivity.
    + rewrite occ2_subst_up.
      rewrite occ_subst.
      erewrite occ_ext
        with (e' := scons (occ e (rec l P' t' a' b')) (scons (occ e t') e)).
      2:{ intros [| []]. all: reflexivity. }
      rewrite occ_scons2.
      assert (occ2 (k0' + k1' + k2' + k3') k1' b' ≤
        occ2 (k0 + k1 + k2 + k3 + occ e (rec l P' t' a' b')) (k1 + occ e t') b')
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

(** ** Weak head reduction (Definition 3.1) *)

Reserved Notation "t →w u" (at level 70).

Inductive red_w : term → term → Prop :=
| w_beta_app i j A B i' j' A' B' t u :
    app i j A B (lam i' j' A' B' t) u →w t <[ u .. ]
| w_beta_pi1 i j A B i' j' A' B' t1 t2 :
    pi1 i j A B (pair i' j' A' B' t1 t2) →w t1
| w_beta_pi2 i j A B i' j' A' B' t1 t2 :
    pi2 i j A B (pair i' j' A' B' t1 t2) →w t2
| w_beta_rec_zero l P a b :
    rec l P zero a b →w a
| w_beta_rec_succ l P t a b :
    rec l P (succ t) a b →w b <[ (rec l P t a b) .: t .. ]
| w_app i j A B t t' u :
    t →w t' →
    app i j A B t u →w app i j A B t' u
| w_pi1 i j A B t t' :
    t →w t' →
    pi1 i j A B t →w pi1 i j A B t'
| w_pi2 i j A B t t' :
    t →w t' →
    pi2 i j A B t →w pi2 i j A B t'
| w_rec l P t t' a b :
    t →w t' →
    rec l P t a b →w rec l P t' a b

where "t →w u" := (red_w t u).

Notation "t →w* u" := (clos_refl_trans term red_w t u) (at level 70).

Lemma red_w_pred_beta t u :
  t →w u →
  t ⇛β u.
Proof.
  intros h. induction h.
  all: first
    [ eapply pb_beta_app' ; [ apply pred_beta_refl | apply pred_beta_refl | reflexivity ]
    | eapply pb_beta_rec_succ' ; [ apply pred_beta_refl .. | reflexivity ]
    | constructor ; first [ eassumption | apply pred_beta_refl ] ].
Qed.

Lemma red_w_star_pred_beta_star t u :
  t →w* u →
  t ⇛β* u.
Proof.
  intros h. induction h.
  - apply rt_step. apply red_w_pred_beta. assumption.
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

(** ** Internal parallel reduction (Definition 6.1) *)

Reserved Notation "t ⇛ι u" (at level 70).

Inductive pred_iota : term → term → Prop :=
| iota_var x : var x ⇛ι var x
| iota_sort l : Sort l ⇛ι Sort l
| iota_pi i j A A' B B' :
    A ⇛β A' → B ⇛β B' → Pi i j A B ⇛ι Pi i j A' B'
| iota_lam i j A A' B B' t t' :
    A ⇛β A' → B ⇛β B' → t ⇛β t' → lam i j A B t ⇛ι lam i j A' B' t'
| iota_app i j A A' B B' t t' u u' :
    A ⇛β A' → B ⇛β B' → t ⇛ι t' → u ⇛β u' → app i j A B t u ⇛ι app i j A' B' t' u'
| iota_sigma i j A A' B B' :
    A ⇛β A' → B ⇛β B' → Sigma i j A B ⇛ι Sigma i j A' B'
| iota_pair i j A A' B B' a a' b b' :
    A ⇛β A' → B ⇛β B' → a ⇛β a' → b ⇛β b' → pair i j A B a b ⇛ι pair i j A' B' a' b'
| iota_pi1 i j A A' B B' t t' :
    A ⇛β A' → B ⇛β B' → t ⇛ι t' → pi1 i j A B t ⇛ι pi1 i j A' B' t'
| iota_pi2 i j A A' B B' t t' :
    A ⇛β A' → B ⇛β B' → t ⇛ι t' → pi2 i j A B t ⇛ι pi2 i j A' B' t'
| iota_unit l : Unit l ⇛ι Unit l
| iota_star l : star l ⇛ι star l
| iota_nat : Nat ⇛ι Nat
| iota_zero : zero ⇛ι zero
| iota_succ t t' : t ⇛β t' → succ t ⇛ι succ t'
| iota_rec l P P' t t' a a' b b' :
    P ⇛β P' → t ⇛ι t' → a ⇛β a' → b ⇛β b' → rec l P t a b ⇛ι rec l P' t' a' b'

where "t ⇛ι u" := (pred_iota t u).

Notation "t ⇛ι* u" := (clos_refl_trans term pred_iota t u) (at level 70).

(** Lemma 6.2(1) *)
Lemma pred_iota_pred_beta t u :
  t ⇛ι u →
  t ⇛β u.
Proof.
  intros h. induction h. all: constructor. all: assumption.
Qed.

Lemma pred_iota_star_pred_beta_star t u :
  t ⇛ι* u →
  t ⇛β* u.
Proof.
  intros h. induction h.
  - apply rt_step. apply pred_iota_pred_beta. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

(** Lemma 6.2(2) *)
Definition iota_inv (s u : term) : Prop :=
  match u with
  | var _ | Sort _ | Unit _ | star _ | Nat | zero => s = u
  | Pi i j A B => ∃ A0 B0, s = Pi i j A0 B0 ∧ A0 ⇛β* A ∧ B0 ⇛β* B
  | Sigma i j A B => ∃ A0 B0, s = Sigma i j A0 B0 ∧ A0 ⇛β* A ∧ B0 ⇛β* B
  | lam i j A B t => ∃ A0 B0 t0, s = lam i j A0 B0 t0 ∧ A0 ⇛β* A ∧ B0 ⇛β* B ∧ t0 ⇛β* t
  | pair i j A B a b =>
    ∃ A0 B0 a0 b0, s = pair i j A0 B0 a0 b0 ∧ A0 ⇛β* A ∧ B0 ⇛β* B ∧ a0 ⇛β* a ∧ b0 ⇛β* b
  | succ t => ∃ t0, s = succ t0 ∧ t0 ⇛β* t
  | app i j A B t u =>
    ∃ A0 B0 t0 u0, s = app i j A0 B0 t0 u0 ∧ A0 ⇛β* A ∧ B0 ⇛β* B ∧ t0 ⇛ι* t ∧ u0 ⇛β* u
  | pi1 i j A B t => ∃ A0 B0 t0, s = pi1 i j A0 B0 t0 ∧ A0 ⇛β* A ∧ B0 ⇛β* B ∧ t0 ⇛ι* t
  | pi2 i j A B t => ∃ A0 B0 t0, s = pi2 i j A0 B0 t0 ∧ A0 ⇛β* A ∧ B0 ⇛β* B ∧ t0 ⇛ι* t
  | rec l P t a b =>
    ∃ P0 t0 a0 b0, s = rec l P0 t0 a0 b0 ∧ P0 ⇛β* P ∧ t0 ⇛ι* t ∧ a0 ⇛β* a ∧ b0 ⇛β* b
  end.

Lemma pred_iota_star_inv s u :
  s ⇛ι* u →
  iota_inv s u.
Proof.
  intros h. induction h as [s u h | s | s v u h1 ih1 h2 ih2].
  - destruct h. all: cbn. all: try reflexivity.
    all: repeat eexists.
    all: try (apply rt_step ; assumption).
  - destruct s. all: cbn. all: try reflexivity.
    all: repeat eexists. all: apply rt_refl.
  - destruct u. all: cbn in ih2 |- *.
    all: try (subst ; assumption).
    all: repeat match goal with h : ∃ _, _ |- _ => destruct h end.
    all: repeat match goal with h : _ ∧ _ |- _ => destruct h end.
    all: subst. all: cbn in ih1.
    all: repeat match goal with h : ∃ _, _ |- _ => destruct h end.
    all: repeat match goal with h : _ ∧ _ |- _ => destruct h end.
    all: subst.
    all: repeat eexists.
    all: eapply rt_trans. all: eassumption.
Qed.

(** ** Factorisation *)

(** Lemma 6.4, by induction on the size of the derivation and then on its height. *)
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
    destruct IHh3 as (s1 & hs1 & hs1'). 1: lia.
    eexists. split.
    + eapply (red_w_star_ctx (λ t, app i j A B t u)). 2: eassumption.
      intros. constructor. assumption.
    + constructor. 3: assumption. all: eapply pbs_pred_beta. all: eassumption.
  - (* first projection *)
    destruct IHh3 as (s1 & hs1 & hs1'). 1: lia.
    eexists. split.
    + eapply (red_w_star_ctx (pi1 i j A B)). 2: eassumption.
      intros. constructor. assumption.
    + constructor. 3: assumption. all: eapply pbs_pred_beta. all: eassumption.
  - (* second projection *)
    destruct IHh3 as (s1 & hs1 & hs1'). 1: lia.
    eexists. split.
    + eapply (red_w_star_ctx (pi2 i j A B)). 2: eassumption.
      intros. constructor. assumption.
    + constructor. 3: assumption. all: eapply pbs_pred_beta. all: eassumption.
  - (* recursor *)
    destruct IHh2 as (s1 & hs1 & hs1'). 1: lia.
    eexists. split.
    + eapply (red_w_star_ctx (λ t, rec l P t a b)). 2: eassumption.
      intros. constructor. assumption.
    + constructor. 2: assumption. all: eapply pbs_pred_beta. all: eassumption.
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
    edestruct (pbs_subst ((rec l P t a b) .: t ..) ((rec l P' t' a' b') .: t' ..)
      (scons (k0 + k1 + k2 + k3) (scons k1 (λ _, 0))) b b' k3)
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

(** Lemma 6.5 *)
Lemma pred_iota_red_w t s s' :
  t ⇛ι s →
  s →w s' →
  t ⇛β s'.
Proof.
  intros ht hs. induction hs in t, ht |- *.
  all: inversion ht ; subst.
  all: try match goal with h : _ ⇛ι lam _ _ _ _ _ |- _ => inversion h ; subst end.
  all: try match goal with h : _ ⇛ι pair _ _ _ _ _ _ |- _ => inversion h ; subst end.
  all: try match goal with h : _ ⇛ι zero |- _ => inversion h ; subst end.
  all: try match goal with h : _ ⇛ι succ _ |- _ => inversion h ; subst end.
  all: econstructor. all: eauto.
Qed.

(** Lemma 6.6 *)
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

(** Proposition 6.7 *)
Theorem w_factorisation t u :
  t ⇛β* u →
  ∃ s, t →w* s ∧ s ⇛ι* u.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  induction h as [| t a u h _ (a' & ha' & ha'')].
  - eexists. split. all: apply rt_refl.
  - apply w_factorisation_pred_beta in h as (t' & ht' & ht'').
    destruct (pred_iota_red_w_star _ _ _ ht'' ha') as (s & hs & hs').
    exists s. split.
    + eapply rt_trans. all: eassumption.
    + eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
Qed.

(** ** Weak head normal forms and weak head normalisation

  Terms without [→w]-steps, and weak head normalisation [t ↘w u]: [t →w* u] where [u]
  has no [→w]-step. Weak head reduction is deterministic, so weak head normal forms are
  unique, and the weak head normal forms of Section 3.1 have no [→w]-step. *)
Definition wnf (t : term) : Prop :=
  ∀ c, ¬ t →w c.

Definition red_w_nf (t u : term) : Prop :=
  t →w* u ∧ wnf u.

Notation "t ↘w u" := (red_w_nf t u) (at level 70).

Lemma red_w_det t a b :
  t →w a →
  t →w b →
  a = b.
Proof.
  intros h1. induction h1 in b |- *. all: intros h2. all: inversion h2. all: subst.
  all: try reflexivity.
  all: try solve [ match goal with h : _ →w _ |- _ => solve [ inversion h ] end ].
  all: f_equal. all: auto.
Qed.

Lemma whnf_refl C C' :
  (∀ C'', ¬ C →w C'') →
  C →w* C' →
  C' = C.
Proof.
  intros hC h. apply clos_rt_rt1n_iff in h. destruct h as [| y z h1 _].
  - reflexivity.
  - exfalso. eapply hC. eassumption.
Qed.

Lemma whnf_unique t a b :
  t →w* a →
  t →w* b →
  (∀ c, ¬ a →w c) →
  (∀ c, ¬ b →w c) →
  a = b.
Proof.
  intros ha. apply clos_rt_rt1n_iff in ha.
  induction ha as [t | t t1 a h1 h ih] in b |- *. all: intros hb na nb.
  - symmetry. eapply whnf_refl. all: eassumption.
  - apply clos_rt_rt1n_iff in hb. destruct hb as [| t2 b h2 hb].
    + exfalso. eapply nb. eassumption.
    + pose proof (red_w_det _ _ _ h1 h2). subst.
      apply ih. 2,3: assumption. apply clos_rt_rt1n_iff. assumption.
Qed.

Lemma red_w_nf_det t a b :
  t ↘w a →
  t ↘w b →
  a = b.
Proof.
  intros [ha na] [hb nb]. eapply whnf_unique. all: eassumption.
Qed.

(** ** Weak head reduction of shapes and spines *)

Lemma pred_iota_star_shape s u :
  s ⇛ι* u →
  shape s = shape u.
Proof.
  intros h. induction h as [s u h | | ]. 2: reflexivity.
  - destruct h. all: reflexivity.
  - congruence.
Qed.

Lemma shape_red_w C C' s :
  shape C = Some s →
  ¬ C →w C'.
Proof.
  intros e h. destruct h. all: discriminate.
Qed.

Lemma spine_red_w C C' :
  spine C →
  ¬ C →w C'.
Proof.
  intros h. induction h in C' |- *. all: intros hw. all: inversion hw. all: subst.
  all: try solve [ inversion h ].
  all: eapply IHh ; eassumption.
Qed.

Lemma wnf_zero : wnf zero.
Proof.
  intros c h. inversion h.
Qed.

Lemma wnf_succ m : wnf (succ m).
Proof.
  intros c h. inversion h.
Qed.

Lemma wnf_shape t s :
  shape t = Some s →
  wnf t.
Proof.
  intros e c. eapply shape_red_w. eassumption.
Qed.

Lemma wnf_spine t :
  spine t →
  wnf t.
Proof.
  intros h c. apply spine_red_w. assumption.
Qed.

Lemma pred_iota_star_spine s u :
  s ⇛ι* u →
  spine u →
  spine s.
Proof.
  intros h hu. induction hu in s, h |- *.
  all: apply pred_iota_star_inv in h ; cbn in h.
  - subst. constructor.
  - destruct h as (? & ? & ? & ? & -> & _ & _ & h & _). constructor. auto.
  - destruct h as (? & ? & ? & -> & _ & _ & h). constructor. auto.
  - destruct h as (? & ? & ? & -> & _ & _ & h). constructor. auto.
  - destruct h as (? & ? & ? & ? & -> & _ & h & _). constructor. auto.
Qed.

Lemma pred_iota_star_whnf s u :
  s ⇛ι* u →
  whnf u →
  whnf s.
Proof.
  intros h hu. destruct hu as [C hC | | | | | | t hs].
  - apply whnf_can. destruct (canonical_shape _ hC) as (sh & e).
    eapply shape_canonical. rewrite (pred_iota_star_shape _ _ h). exact e.
  - apply pred_iota_star_inv in h. cbn in h. destruct h as (? & ? & ? & -> & _). apply whnf_lam.
  - apply pred_iota_star_inv in h. cbn in h. destruct h as (? & ? & ? & ? & -> & _). apply whnf_pair.
  - apply pred_iota_star_inv in h. cbn in h. subst. apply whnf_star.
  - apply pred_iota_star_inv in h. cbn in h. subst. apply whnf_zero.
  - apply pred_iota_star_inv in h. cbn in h. destruct h as (? & -> & _). apply whnf_succ.
  - apply whnf_ne. eapply pred_iota_star_spine. all: eassumption.
Qed.

Lemma wnf_whnf t :
  whnf t →
  wnf t.
Proof.
  intros h. destruct h as [C hC | | | | | | t hs].
  - destruct (canonical_shape _ hC) as (sh & e). eapply wnf_shape. eassumption.
  - intros c hc. inversion hc.
  - intros c hc. inversion hc.
  - intros c hc. inversion hc.
  - apply wnf_zero.
  - apply wnf_succ.
  - apply wnf_spine. assumption.
Qed.

End Make.
