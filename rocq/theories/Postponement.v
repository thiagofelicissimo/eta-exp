From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators Operators_Properties Lia.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction AbstractRewriting ParallelBeta ParallelEta HeadReduction
  Commutation Confluence.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * η-postponement (Section 9) *)

(** ** Preliminaries on β-reduction *)

Lemma red_beta_ren ρ t u :
  t →β u →
  ρ ⋅ t →β ρ ⋅ u.
Proof.
  intros h. induction h in ρ |- *.
  all: try solve [ cbn ; constructor ; eauto ].
  cbn. replace (ρ ⋅ t <[ u .. ]) with ((upRen_term_term ρ ⋅ t) <[ (ρ ⋅ u) .. ]).
  - constructor.
  - rasimpl. reflexivity.
Qed.

(** Renaming reflects β-steps. *)

Lemma red_beta_ren_reflect ρ s p :
  ρ ⋅ s →β p →
  ∃ s', s →β s' ∧ p = ρ ⋅ s'.
Proof.
  intros h. remember (ρ ⋅ s) as t eqn:e. symmetry in e.
  induction h in ρ, s, e |- *.
  all: ren_inv.
  all: try solve [
    edestruct IHh as (? & ? & ->) ; [ reflexivity | ] ;
    eexists ; split ; [ constructor ; eassumption | reflexivity ]
  ].
  all: try solve [ eexists ; split ; [ constructor | reflexivity ] ].
  - eexists. split. 1: constructor.
    rasimpl. reflexivity.
Qed.

(** ** Substitution and η-expansion (Lemma 9.1) *)

Theorem red_eta_subst Γ Δ σ s s' B :
  Γ ⊢ s →η s' : B →
  subst_typing Δ σ Γ →
  Δ ⊢ s <[ σ ] →η s' <[ σ ] : B.
Proof.
  intros h. induction h in Δ, σ |- *.
  all: intros hσ.
  all: try solve [
    cbn ; econstructor ;
    eauto using typing_subst, subst_typing_up
  ].
  rewrite eta_exp_subst. constructor. 1: assumption.
  eapply typing_subst. all: eassumption.
Qed.

Corollary red_eta_subst_one Γ s s' q A B :
  Γ ,, A ⊢ s →η s' : B →
  Γ ⊢ q : A →
  Γ ⊢ s <[ q .. ] →η s' <[ q .. ] : B.
Proof.
  intros hs hq. eapply red_eta_subst. 1: eassumption.
  apply subst_typing_one. assumption.
Qed.

Lemma red_eta_subst_arg Γ s q q' A B :
  Γ ,, A ⊢ s : B →
  Γ ⊢ q →η q' : A →
  Γ ⊢ s <[ q .. ] →η* s <[ q' .. ] : B.
Proof.
  intros hs hq. apply pred_eta_red_eta_star.
  eapply pred_eta_subst_one.
  - apply pred_eta_refl. eassumption.
  - apply red_eta_pred_eta. assumption.
Qed.

(** ** Postponement without products (Theorem 9.2)

  The fragment without products: product-free types, and terms without
  pairs or projections whose abstractions are annotated with product-free
  types, in product-free contexts. *)

Inductive prodfree_ty : ty → Prop :=
| pf_base n : prodfree_ty (tBase n)
| pf_nat : prodfree_ty tNat
| pf_arr A B : prodfree_ty A → prodfree_ty B → prodfree_ty (A ⇒ B)
| pf_unit : prodfree_ty tUnit.

Fixpoint prodfree (t : term) : Prop :=
  match t with
  | var x => True
  | lam A t => prodfree_ty A ∧ prodfree t
  | app t u => prodfree t ∧ prodfree u
  | pair _ _ | pi1 _ | pi2 _ => False
  | star | zero => True
  | succ t => prodfree t
  | rec n a b => prodfree n ∧ prodfree a ∧ prodfree b
  end.

Definition prodfree_ctx (Γ : ctx) :=
  ∀ x A, Γ ∋ x : A → prodfree_ty A.

Lemma prodfree_ctx_cons Γ A :
  prodfree_ctx Γ →
  prodfree_ty A →
  prodfree_ctx (Γ ,, A).
Proof.
  intros hΓ hA [| x] B hx.
  - cbn in hx. inversion hx. subst. assumption.
  - eapply hΓ. exact hx.
Qed.

(** In the fragment, all terms have product-free types. *)

Lemma typing_prodfree Γ t A :
  Γ ⊢ t : A →
  prodfree_ctx Γ →
  prodfree t →
  prodfree_ty A.
Proof.
  intros h hΓ ht. induction h.
  all: cbn in ht.
  all: try contradiction.
  all: try solve [ constructor ].
  - eapply hΓ. eassumption.
  - destruct ht. constructor. 1: assumption.
    apply IHh. 2: assumption.
    apply prodfree_ctx_cons. all: assumption.
  - destruct ht as [ht hu].
    specialize (IHh1 hΓ ht). inversion IHh1. assumption.
  - intuition auto.
Qed.

(** Inversion of [→η] on a target of type [tNat]: there is no expansion at
    the root. *)

Lemma red_eta_zero_inv Γ t :
  ¬ Γ ⊢ t →η zero : tNat.
Proof.
  intros h. inversion h ; subst.
  match goal with h : negative _ |- _ => inversion h end.
Qed.

Lemma red_eta_succ_inv Γ t m1 :
  Γ ⊢ t →η succ m1 : tNat →
  ∃ m, t = succ m ∧ Γ ⊢ m →η m1 : tNat.
Proof.
  intros h. inversion h ; subst.
  - match goal with h : negative _ |- _ => inversion h end.
  - eauto.
Qed.

(** Inversion of [→η] on an abstraction. *)

Lemma red_eta_lam_inv Γ t B p1 T :
  Γ ⊢ t →η lam B p1 : T →
  (∃ A, T = B ⇒ A ∧ p1 = app (S ⋅ t) (var 0)) ∨
  (∃ p A, t = lam B p ∧ T = B ⇒ A ∧ Γ ,, B ⊢ p →η p1 : A).
Proof.
  intros h. inversion h ; subst.
  - match goal with h : negative _ |- _ => destruct h end.
    all: cbn in *. all: try discriminate.
    match goal with e : lam _ _ = lam _ _ |- _ => inversion e end.
    subst. left. eauto.
  - right. eauto.
Qed.

Lemma red_eta_typing_l Γ t u A :
  Γ ⊢ t →η u : A →
  Γ ⊢ t : A.
Proof.
  intros h. apply red_eta_typing in h. intuition auto.
Qed.

Lemma red_eta_typing_r Γ t u A :
  Γ ⊢ t →η u : A →
  Γ ⊢ u : A.
Proof.
  intros h. apply red_eta_typing in h. intuition auto.
Qed.

Ltac typ :=
  solve [ eauto using typing, typing_red_beta, typing_shift, typing_subst_one,
    red_eta_typing_l, red_eta_typing_r ].

Ltac eta_step :=
  apply rt_step ; econstructor ; solve [ eassumption | typ ].

Theorem eta_postponement Γ t t1 u A :
  prodfree_ctx Γ →
  prodfree t →
  Γ ⊢ t →η t1 : A →
  t1 →β u →
  t = u ∨ ∃ t2, t →β t2 ∧ Γ ⊢ t2 →η* u : A.
Proof.
  intros hΓ hpf h. induction h in hΓ, hpf, u |- *.
  all: intros hβ.
  all: cbn in hpf.
  all: try contradiction.
  - (* expansion at the root *)
    assert (hA : prodfree_ty A) by (eapply typing_prodfree ; eassumption).
    destruct H. all: inversion hA. all: subst.
    2: inversion hβ.
    cbn in hβ. inversion hβ. subst.
    match goal with h : app _ _ →β _ |- _ => inversion h ; subst end.
    + (* the redex is t z: then t is an abstraction and u = t *)
      left.
      match goal with e : lam _ _ = S ⋅ _ |- _ => symmetry in e end.
      ren_inv.
      match goal with h : _ ⊢ lam _ _ : _ |- _ => inversion h ; subst end.
      symmetry. f_equal. apply subst_up_shift_var_zero.
    + (* the redex lies in t *)
      match goal with h : S ⋅ _ →β _ |- _ =>
        apply red_beta_ren_reflect in h as (t' & ht' & ->)
      end.
      right. exists t'. split. 1: assumption.
      apply rt_step. replace (lam A (app (S ⋅ t') (var 0)))
        with (eta_exp (A ⇒ B) t') by reflexivity.
      constructor. 1: constructor.
      eapply typing_red_beta. all: eassumption.
    + match goal with h : var _ →β _ |- _ => inversion h end.
  - (* abstraction *)
    destruct hpf as [hA hpf].
    inversion hβ ; subst.
    edestruct IHh as [-> | (t2 & h2 & h2')].
    1: apply prodfree_ctx_cons. all: try eassumption.
    + left. reflexivity.
    + right. eexists. split.
      * constructor. eassumption.
      * red_eta_star_ctx (lam A). eassumption.
  - (* expansion in the function of an application *)
    destruct hpf as [hpf hpf'].
    inversion hβ ; subst.
    + (* the redex is at the root *)
      match goal with h : _ ⊢ _ →η lam _ _ : _ |- _ =>
        apply red_eta_lam_inv in h as [(A' & e & ->) | (p & A' & -> & e & hp)]
      end.
      all: inversion e. all: subst.
      * left. rasimpl. reflexivity.
      * right. eexists. split. 1: constructor.
        apply rt_step. eapply red_eta_subst_one. all: eassumption.
    + (* the redex lies in the function *)
      edestruct IHh as [-> | (t2 & h2 & h2')]. 1-3: eassumption.
      * left. reflexivity.
      * right. eexists. split.
        -- constructor. eassumption.
        -- red_eta_star_ctx (λ t, app t u0). eassumption.
    + (* the redex lies in the argument *)
      right. eexists. split.
      * apply beta_app_r. eassumption.
      * eta_step.
  - (* expansion in the argument of an application *)
    destruct hpf as [hpf hpf'].
    inversion hβ ; subst.
    + (* the redex is at the root *)
      right. eexists. split. 1: constructor.
      match goal with h : _ ⊢ lam _ _ : _ |- _ => inversion h ; subst end.
      eapply red_eta_subst_arg. all: eassumption.
    + (* the redex lies in the function *)
      right. eexists. split.
      * apply beta_app_l. eassumption.
      * eta_step.
    + (* the redex lies in the argument *)
      edestruct IHh as [-> | (t2 & h2 & h2')]. 1-3: eassumption.
      * left. reflexivity.
      * right. eexists. split.
        -- apply beta_app_r. eassumption.
        -- red_eta_star_ctx (app t). eassumption.
  - (* successor *)
    inversion hβ ; subst.
    edestruct IHh as [-> | (t2 & h2 & h2')]. 1-3: eassumption.
    + left. reflexivity.
    + right. eexists. split.
      * constructor. eassumption.
      * red_eta_star_ctx succ. eassumption.
  - (* expansion in the principal argument of a recursor *)
    destruct hpf as (hpfn & hpfa & hpfb).
    inversion hβ ; subst.
    + exfalso. eapply red_eta_zero_inv. eassumption.
    + match goal with h : _ ⊢ _ →η succ _ : _ |- _ =>
        apply red_eta_succ_inv in h as (m & -> & hm)
      end.
      pose proof hm as hm'. apply red_eta_typing in hm' as [? ?].
      right. eexists. split. 1: constructor.
      eapply rt_trans.
      * apply rt_step. eapply eta_app_l. 1: eapply eta_app_r.
        all: first [ eassumption | typ ].
      * apply rt_step. eapply eta_app_r. 1: typ.
        econstructor. all: eassumption.
    + edestruct IHh as [-> | (t2 & h2 & h2')]. 1-3: eassumption.
      * left. reflexivity.
      * right. eexists. split.
        -- apply beta_rec_n. eassumption.
        -- red_eta_star_ctx (λ n, rec n a b). eassumption.
    + right. eexists. split.
      * apply beta_rec_a. eassumption.
      * eta_step.
    + right. eexists. split.
      * apply beta_rec_b. eassumption.
      * eta_step.
  - (* expansion in the base case of a recursor *)
    destruct hpf as (hpfn & hpfa & hpfb).
    inversion hβ ; subst.
    + right. eexists. split. 1: constructor.
      apply rt_step. assumption.
    + match goal with h : _ ⊢ succ _ : _ |- _ => inversion h ; subst end.
      right. eexists. split. 1: constructor.
      apply rt_step. eapply eta_app_r. 1: typ.
      econstructor. all: eassumption.
    + right. eexists. split.
      * apply beta_rec_n. eassumption.
      * eta_step.
    + edestruct IHh as [-> | (t2 & h2 & h2')]. 1-3: eassumption.
      * left. reflexivity.
      * right. eexists. split.
        -- apply beta_rec_a. eassumption.
        -- red_eta_star_ctx (λ a, rec n a b). eassumption.
    + right. eexists. split.
      * apply beta_rec_b. eassumption.
      * eta_step.
  - (* expansion in the step case of a recursor *)
    destruct hpf as (hpfn & hpfa & hpfb).
    inversion hβ ; subst.
    + right. eexists. split. 1: constructor.
      apply rt_refl.
    + match goal with h : _ ⊢ succ _ : _ |- _ => inversion h ; subst end.
      right. eexists. split. 1: constructor.
      eapply rt_trans.
      * apply rt_step. eapply eta_app_l. 1: eapply eta_app_l.
        all: first [ eassumption | typ ].
      * apply rt_step. eapply eta_app_r. 1: typ.
        econstructor. all: eassumption.
    + right. eexists. split.
      * apply beta_rec_n. eassumption.
      * eta_step.
    + right. eexists. split.
      * apply beta_rec_a. eassumption.
      * eta_step.
    + edestruct IHh as [-> | (t2 & h2 & h2')]. 1-3: eassumption.
      * left. reflexivity.
      * right. eexists. split.
        -- apply beta_rec_b. eassumption.
        -- red_eta_star_ctx (rec n a). eassumption.
Qed.

(** A term is β-normal when it has no β-reduct, that is, when it contains no
    β-redex. *)

Definition beta_normal (t : term) :=
  ∀ u, ¬ t →β u.

(** Remark 9.3: Theorem 9.2 fails with products. *)

Lemma pair_var_beta_normal x y :
  beta_normal (pair (var x) (var y)).
Proof.
  intros u h. inversion h ; subst.
  all: match goal with h : var _ →β _ |- _ => inversion h end.
Qed.

Example eta_postponement_products :
  let Γ := [tBase 0 ; tBase 1] in
  let t := pair (var 0) (var 1) in
  let u := pair (var 0) (pi2 t) in
  Γ ⊢ t →η eta_exp (tBase 0 ⊗ tBase 1) t : tBase 0 ⊗ tBase 1 ∧
  eta_exp (tBase 0 ⊗ tBase 1) t →β u ∧
  t ≠ u ∧
  ¬ ∃ t2, t →β t2.
Proof.
  cbn zeta. split. 2: split. 3: split.
  - apply eta_root. 1: constructor.
    constructor. all: constructor. all: reflexivity.
  - constructor. constructor.
  - discriminate.
  - intros (t2 & h). eapply pair_var_beta_normal. eassumption.
Qed.

(** ** Postponement for parallel reductions *)

(** Complete developments commute with renamings. *)

(** Unfolding [cd] on eliminations whose principal argument does not form
    a redex. *)

Definition is_lam t :=
  match t with lam _ _ => True | _ => False end.

Definition is_pair t :=
  match t with pair _ _ => True | _ => False end.

Definition is_num t :=
  match t with zero | succ _ => True | _ => False end.

Lemma is_lam_dec t :
  is_lam t ∨ ¬ is_lam t.
Proof.
  destruct t. all: cbn. all: auto.
Qed.

Lemma is_pair_dec t :
  is_pair t ∨ ¬ is_pair t.
Proof.
  destruct t. all: cbn. all: auto.
Qed.

Lemma is_num_dec t :
  is_num t ∨ ¬ is_num t.
Proof.
  destruct t. all: cbn. all: auto.
Qed.

Lemma cd_app_nonlam t u :
  ¬ is_lam t →
  cd (app t u) = app (cd t) (cd u).
Proof.
  intros h. destruct t. all: try reflexivity. cbn in h. contradiction.
Qed.

Lemma cd_pi1_nonpair t :
  ¬ is_pair t →
  cd (pi1 t) = pi1 (cd t).
Proof.
  intros h. destruct t. all: try reflexivity. cbn in h. contradiction.
Qed.

Lemma cd_pi2_nonpair t :
  ¬ is_pair t →
  cd (pi2 t) = pi2 (cd t).
Proof.
  intros h. destruct t. all: try reflexivity. cbn in h. contradiction.
Qed.

Lemma cd_rec_nonnum n a b :
  ¬ is_num n →
  cd (rec n a b) = rec (cd n) (cd a) (cd b).
Proof.
  intros h. destruct n. all: try reflexivity. all: cbn in h. all: contradiction.
Qed.

Lemma is_lam_ren ρ t :
  is_lam (ρ ⋅ t) ↔ is_lam t.
Proof.
  destruct t. all: cbn. all: reflexivity.
Qed.

Lemma is_pair_ren ρ t :
  is_pair (ρ ⋅ t) ↔ is_pair t.
Proof.
  destruct t. all: cbn. all: reflexivity.
Qed.

Lemma is_num_ren ρ t :
  is_num (ρ ⋅ t) ↔ is_num t.
Proof.
  destruct t. all: cbn. all: reflexivity.
Qed.

Arguments cd t : simpl nomatch.

Lemma cd_ren ρ t :
  cd (ρ ⋅ t) = ρ ⋅ cd t.
Proof.
  induction t in ρ |- *.
  all: try solve [ cbn ; f_equal ; eauto ].
  (* The remaining cases are the ones where [cd] inspects a subterm. *)
  all: match goal with
  | |- cd (_ ⋅ app ?t _) = _ => destruct t
  | |- cd (_ ⋅ pi1 ?t) = _ => destruct t
  | |- cd (_ ⋅ pi2 ?t) = _ => destruct t
  | |- cd (_ ⋅ rec ?t _ _) = _ => destruct t
  end.
  all: cbn in *.
  all: repeat match goal with IH : ∀ ρ : nat → nat, _ |- _ => specialize (IH ρ) end.
  all: repeat match goal with
  | h : lam _ _ = lam _ _ |- _ => injection h ; clear h ; intros
  | h : pair _ _ = pair _ _ |- _ => injection h ; clear h ; intros
  | h : succ _ = succ _ |- _ => injection h ; clear h ; intros
  end.
  all: repeat match goal with e : cd _ = _ |- _ => rewrite e ; clear e end.
  all: rasimpl.
  all: reflexivity.
Qed.

(** *** Complete developments absorb expansions (Lemma 9.4) *)

Definition is_intro t :=
  match t with
  | lam _ _ | pair _ _ | star | zero | succ _ => True
  | _ => False
  end.

Lemma is_intro_dec t :
  is_intro t ∨ ¬ is_intro t.
Proof.
  destruct t. all: cbn. all: auto.
Qed.

Lemma negative_dec A :
  negative A ∨ ¬ negative A.
Proof.
  destruct A.
  all: try solve [ left ; constructor ].
  all: right. all: intros h. all: inversion h.
Qed.

Lemma eta_exp_intro A m :
  negative A →
  is_intro (eta_exp A m).
Proof.
  intros []. all: cbn. all: auto.
Qed.

Lemma cd_eta_exp_intro Γ A m :
  Γ ⊢ m : A →
  is_intro m →
  cd (eta_exp A m) = cd m.
Proof.
  intros h hm. destruct m. all: cbn in hm. all: try contradiction.
  all: inversion h. all: subst. all: cbn. all: try reflexivity.
  f_equal. rewrite cd_ren. apply subst_up_shift_var_zero.
Qed.

Lemma cd_eta_exp_nonintro A m :
  ¬ is_intro m →
  cd (eta_exp A m) = eta_exp A (cd m).
Proof.
  intros hm. destruct A. all: cbn. all: try reflexivity.
  - rewrite cd_app_nonlam.
    + rewrite cd_ren. reflexivity.
    + rewrite is_lam_ren. destruct m. all: cbn in *. all: auto.
  - rewrite cd_pi1_nonpair, cd_pi2_nonpair. 1: reflexivity.
    all: destruct m. all: cbn in *. all: auto.
Qed.

Lemma cd_eta_n Γ A n c :
  Γ ⊢ c : A →
  cd (eta_n A n c) = cd c ∨ cd (eta_n A n c) = eta_exp A (cd c).
Proof.
  intros h. destruct (negative_dec A) as [hA | hA].
  2:{ left. rewrite eta_n_not_negative. 2: assumption. reflexivity. }
  induction n.
  - left. reflexivity.
  - rewrite eta_n_S.
    destruct (is_intro_dec (eta_n A n c)) as [hi | hi].
    + rewrite cd_eta_exp_intro with (Γ := Γ). 2,3: auto using typing_eta_n.
      assumption.
    + rewrite cd_eta_exp_nonintro. 2: assumption.
      destruct n.
      * right. reflexivity.
      * exfalso. apply hi. rewrite eta_n_S. apply eta_exp_intro. assumption.
Qed.

Lemma cd_app_eta_exp A B m q :
  cd (app (eta_exp (A ⇒ B) m) q) = cd (app m q).
Proof.
  cbn. destruct (is_lam_dec m) as [hm | hm].
  - destruct m. all: cbn in hm. all: try contradiction.
    cbn. rewrite cd_ren. rewrite subst_up_shift_var_zero. reflexivity.
  - rewrite cd_app_nonlam.
    2:{ rewrite is_lam_ren. assumption. }
    rewrite (cd_app_nonlam m). 2: assumption.
    rewrite cd_ren. cbn. rasimpl. reflexivity.
Qed.

Lemma cd_app_eta_n A B n m q :
  cd (app (eta_n (A ⇒ B) n m) q) = cd (app m q).
Proof.
  induction n.
  - reflexivity.
  - rewrite eta_n_S, cd_app_eta_exp. assumption.
Qed.

Lemma cd_pi1_eta_n A B n m :
  cd (pi1 (eta_n (A ⊗ B) n m)) = cd (pi1 m).
Proof.
  induction n.
  - reflexivity.
  - rewrite eta_n_S. cbn. assumption.
Qed.

Lemma cd_pi2_eta_n A B n m :
  cd (pi2 (eta_n (A ⊗ B) n m)) = cd (pi2 m).
Proof.
  induction n.
  - reflexivity.
  - rewrite eta_n_S. cbn. assumption.
Qed.

(** *** Complete developments preserve parallel expansion (Proposition 9.5)

  The paper proceeds by induction on [t], but applies the induction
  hypothesis to subterms of subterms (the body of the abstraction in a
  β-redex, and the predecessor in [rec (succ m) a b]). We use induction on
  the size of [t]. *)

Fixpoint size (t : term) : nat :=
  match t with
  | var _ | star | zero => 1
  | lam _ t | pi1 t | pi2 t | succ t => S (size t)
  | app t u | pair t u => S (size t + size u)
  | rec n a b => S (size n + size a + size b)
  end.

Lemma typing_cd Γ t A :
  Γ ⊢ t : A →
  Γ ⊢ cd t : A.
Proof.
  intros h. eapply typing_pred_beta. 1: eassumption.
  apply pred_beta_cd.
Qed.

(** A congruence step does not change the head constructor. *)

Lemma pred_eta_cong_is_lam Γ t c A :
  pred_eta_cong Γ t c A →
  ¬ is_lam t →
  ¬ is_lam c.
Proof.
  intros h. destruct h. all: cbn. all: auto.
Qed.

Lemma pred_eta_cong_is_pair Γ t c A :
  pred_eta_cong Γ t c A →
  ¬ is_pair t →
  ¬ is_pair c.
Proof.
  intros h. destruct h. all: cbn. all: auto.
Qed.

Lemma pred_eta_cong_is_num Γ t c A :
  pred_eta_cong Γ t c A →
  ¬ is_num t →
  ¬ is_num c.
Proof.
  intros h. destruct h. all: cbn. all: auto.
Qed.

Lemma pred_eta_cd_aux k :
  ∀ Γ t t1 A,
    size t < k →
    Γ ⊢ t ⇛η t1 : A →
    Γ ⊢ cd t ⇛η cd t1 : A.
Proof.
  induction k as [| k IH].
  1: intros ; lia.
  intros Γ t t1 A hk h.
  apply pred_eta_inv in h as (n & c & hc & ->).
  pose proof hc as hc'. apply pred_eta_cong_pred_eta, pred_eta_typing_r in hc'.
  (* It suffices to show [cd t ⇛η cd c]. *)
  enough (Γ ⊢ cd t ⇛η cd c : A) as hcd.
  { destruct (cd_eta_n Γ A n c) as [-> | ->]. 1: assumption.
    all: auto using pred_eta_eta_exp. }
  destruct hc.
  - (* variable *)
    apply pred_eta_refl. constructor. assumption.
  - (* abstraction *)
    cbn. constructor. apply IH. 2: assumption.
    cbn in hk. lia.
  - (* application *)
    rename t' into s1.
    pose proof H as hs.
    apply pred_eta_inv in hs as (m & d & hd & ->).
    rewrite cd_app_eta_n.
    destruct (is_lam_dec t) as [hl | hl].
    + destruct t. all: cbn in hl. all: try contradiction.
      inversion hd. subst.
      cbn. eapply pred_eta_subst_one.
      * apply IH. 2: eassumption. cbn in hk. lia.
      * apply IH. 2: eassumption. cbn in hk. lia.
    + rewrite !cd_app_nonlam.
      2,3: first [ assumption | eapply pred_eta_cong_is_lam ; eassumption ].
      econstructor.
      * apply IH. 2: apply pred_eta_cong_pred_eta ; eassumption.
        cbn in hk. lia.
      * apply IH. 2: eassumption. cbn in hk. lia.
  - (* pair *)
    cbn. constructor.
    all: apply IH. 2,4: assumption.
    all: cbn in hk. all: lia.
  - (* first projection *)
    rename t' into s1.
    pose proof H as hs.
    apply pred_eta_inv in hs as (m & d & hd & ->).
    rewrite cd_pi1_eta_n.
    destruct (is_pair_dec t) as [hp | hp].
    + destruct t. all: cbn in hp. all: try contradiction.
      inversion hd. subst.
      cbn. apply IH. 2: eassumption. cbn in hk. lia.
    + rewrite !cd_pi1_nonpair.
      2,3: first [ assumption | eapply pred_eta_cong_is_pair ; eassumption ].
      econstructor. apply IH. 2: apply pred_eta_cong_pred_eta ; eassumption.
      cbn in hk. lia.
  - (* second projection *)
    rename t' into s1.
    pose proof H as hs.
    apply pred_eta_inv in hs as (m & d & hd & ->).
    rewrite cd_pi2_eta_n.
    destruct (is_pair_dec t) as [hp | hp].
    + destruct t. all: cbn in hp. all: try contradiction.
      inversion hd. subst.
      cbn. apply IH. 2: eassumption. cbn in hk. lia.
    + rewrite !cd_pi2_nonpair.
      2,3: first [ assumption | eapply pred_eta_cong_is_pair ; eassumption ].
      econstructor. apply IH. 2: apply pred_eta_cong_pred_eta ; eassumption.
      cbn in hk. lia.
  - (* unit *)
    constructor.
  - (* zero *)
    constructor.
  - (* successor *)
    cbn. constructor. apply IH. 2: assumption.
    cbn in hk. lia.
  - (* recursor *)
    pose proof H as hn.
    apply pred_eta_inv_not_negative in hn. 2: apply not_negative_nat.
    destruct (is_num_dec n0) as [hnum | hnum].
    + destruct n0. all: cbn in hnum. all: try contradiction.
      all: inversion hn. all: subst.
      * cbn. apply IH. 2: assumption. cbn in hk. lia.
      * match goal with h : _ ⊢ ?m ⇛η ?m' : tNat, h' : _ ⊢ succ ?m ⇛η _ : _ |- _ =>
          assert (Γ ⊢ cd m ⇛η cd m' : tNat)
            by (apply IH ; [ cbn in hk ; lia | assumption ])
        end.
        assert (Γ ⊢ cd a ⇛η cd a' : A) by (apply IH ; [ cbn in hk ; lia | assumption ]).
        assert (Γ ⊢ cd b ⇛η cd b' : tNat ⇒ A ⇒ A)
          by (apply IH ; [ cbn in hk ; lia | assumption ]).
        cbn. econstructor. 1: econstructor.
        all: try eassumption.
        econstructor. all: eassumption.
    + rewrite !cd_rec_nonnum.
      2,3: first [ assumption | eapply pred_eta_cong_is_num ; eassumption ].
      econstructor.
      all: apply IH. 2,4,6: assumption.
      all: cbn in hk. all: lia.
Qed.

Theorem pred_eta_cd Γ t t1 A :
  Γ ⊢ t ⇛η t1 : A →
  Γ ⊢ cd t ⇛η cd t1 : A.
Proof.
  intros h. eapply pred_eta_cd_aux. 2: eassumption.
  constructor.
Qed.

(** *** Parallel η-postponement (Theorem 9.6) *)

Theorem parallel_postponement Γ t t1 u A :
  Γ ⊢ t ⇛η t1 : A →
  t1 ⇛β u →
  t ⇛β cd t ∧ Γ ⊢ cd t ⇛η cd t1 : A ∧ u ⇛β cd t1.
Proof.
  intros h1 h2. split. 2: split.
  - apply pred_beta_cd.
  - apply pred_eta_cd. assumption.
  - apply triangle. assumption.
Qed.

(** ** Reductions to β-normal forms *)

(** Lemma 9.7 *)

Lemma beta_normal_pred_beta u w :
  beta_normal u →
  u ⇛β w →
  w = u.
Proof.
  intros hu h.
  apply pred_beta_red_beta_star, clos_rt_rt1n_iff in h.
  destruct h as [| v w h _].
  - reflexivity.
  - exfalso. eapply hu. eassumption.
Qed.

Section NormalPostponement.

Context (Γ : ctx) (A : ty).

Notation "t ⇛βᵗ u" := (pred_beta_ty Γ A t u) (at level 70).
Notation "t ⇛ηᵗ u" := (pred_eta_ty Γ A t u) (at level 70).

(** Lemma 9.8 *)

Lemma postpone_normal n t t1 b u :
  t ⇛ηᵗ t1 →
  nsteps (pred_beta_ty Γ A) n t1 b →
  clos_refl_trans term (pred_eta_ty Γ A) b u →
  beta_normal u →
  ∃ v,
    clos_refl_trans term (pred_beta_ty Γ A) t v ∧
    clos_refl_trans term (pred_eta_ty Γ A) v u.
Proof.
  intros h1 h2 h3 hu.
  induction n as [| n IH] in t, t1, b, h1, h2, h3 |- *.
  all: inversion h2 as [| ? ? c ? hc hcb]. all: subst.
  - exists t. split.
    + apply rt_refl.
    + eapply rt_trans. 2: eassumption.
      apply rt_step. assumption.
  - destruct hc as [ht1 hc].
    destruct (parallel_postponement Γ t t1 c A h1 hc) as (ht & hcd & hc').
    assert (htt : Γ ⊢ t : A) by (eapply pred_eta_typing_l ; eassumption).
    assert (hct : Γ ⊢ c : A) by (eapply typing_pred_beta ; [ exact ht1 | exact hc ]).
    (* Strip [c ⇛β cd t1] against [c ⇛β^(n-1) b]. *)
    assert (hβ : commute (pred_beta_ty Γ A) (pred_beta_ty Γ A)).
    { apply diamond_commute. apply pred_beta_ty_diamond. }
    destruct (strip_nsteps _ _ n hβ c (cd t1) b)
      as (d & hd & hbd).
    1: split ; assumption.
    1: assumption.
    (* Strip [b ⇛β d] against [b ⇛η* u]. *)
    destruct (strip _ _ (pred_beta_eta_ty_commute Γ A) b d u hbd h3)
      as (e & he & hue).
    destruct hue as [_ hue].
    apply beta_normal_pred_beta in hue as ->. 2: assumption.
    edestruct (IH (cd t) (cd t1) d) as (v & hv & hv'). 1-3: eassumption.
    exists v. split. 2: assumption.
    eapply rt_trans. 2: eassumption.
    apply rt_step. split. all: assumption.
Qed.

Lemma pred_beta_ty_star_red_beta_star t u :
  clos_refl_trans term (pred_beta_ty Γ A) t u →
  t →β* u.
Proof.
  intros h. induction h as [t u [_ h] | | ].
  - apply pred_beta_red_beta_star. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma pred_eta_ty_star_red_eta_star t u :
  clos_refl_trans term (pred_eta_ty Γ A) t u →
  Γ ⊢ t →η* u : A.
Proof.
  intros h. induction h as [t u h | | ].
  - apply pred_eta_red_eta_star. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

(** Theorem 9.9 *)

Theorem normal_postponement t u :
  Γ ⊢ t →βη* u : A →
  beta_normal u →
  ∃ v, t →β* v ∧ Γ ⊢ v →η* u : A.
Proof.
  intros h hu.
  assert (h' : clos_refl_trans term (pred_beta_eta Γ A) t u).
  { eapply star_incl. 2: eassumption. apply red_beta_eta_pred_beta_eta. }
  clear h.
  enough (∃ v,
    clos_refl_trans term (pred_beta_ty Γ A) t v ∧
    clos_refl_trans term (pred_eta_ty Γ A) v u) as (v & hv & hv').
  { exists v. split.
    - apply pred_beta_ty_star_red_beta_star. assumption.
    - apply pred_eta_ty_star_red_eta_star. assumption. }
  apply clos_rt_rt1n_iff in h'.
  induction h' as [| t a u [ha | ha] _ IH].
  - eexists. split. all: apply rt_refl.
  - destruct IH as (b & hb & hbu). 1: assumption.
    exists b. split. 2: assumption.
    eapply rt_trans. 2: eassumption.
    apply rt_step. assumption.
  - destruct IH as (b & hb & hbu). 1: assumption.
    apply star_nsteps in hb as (n & hb).
    eapply postpone_normal. all: eassumption.
Qed.

End NormalPostponement.
