From Stdlib Require Import Utf8 List Relation_Definitions Relation_Operators Operators_Properties Lia.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl
  Typing Reduction AbstractRewriting ParallelBeta ParallelEta HeadReduction
  Commutation Confluence.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * η-postponement (Section 10) *)

(** ** Postponement for parallel reductions *)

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

Lemma cd_rec_nonnum A n a b :
  ¬ is_num n →
  cd (rec A n a b) = rec A (cd n) (cd a) (cd b).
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

(** Complete developments commute with renamings. *)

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
  | |- cd (_ ⋅ rec _ ?t _ _) = _ => destruct t
  end.
  all: cbn.
  all: repeat match goal with
  | IH : ∀ ρ : nat → nat, cd (ρ ⋅ ?s) = _ |- context [ cd (?r ⋅ ?s) ] =>
    rewrite (IH r)
  end.
  all: cbn in *.
  all: repeat match goal with IH : ∀ ρ : nat → nat, _ |- _ => specialize (IH ρ) end.
  all: repeat match goal with
  | h : lam _ _ = lam _ _ |- _ => injection h ; clear h ; intros
  | h : pair _ _ = pair _ _ |- _ => injection h ; clear h ; intros
  | h : succ _ = succ _ |- _ => injection h ; clear h ; intros
  end.
  all: repeat match goal with e : cd _ = _ |- _ => rewrite e ; clear e end.
  all: first [ rasimpl ; reflexivity | asimpl ; reflexivity ].
Qed.

(** *** Complete developments absorb expansions (Lemma 10.2) *)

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

(** *** Complete developments preserve parallel expansion (Proposition 10.3)

  The paper proceeds by induction on [t], but applies the induction
  hypothesis to subterms of subterms (the body of the abstraction in a
  β-redex, and the predecessor in [rec (succ m) a b]). We use induction on
  the size of [t]. *)

Fixpoint size (t : term) : nat :=
  match t with
  | var _ | star | zero => 1
  | lam _ t | pi1 t | pi2 t | succ t => S (size t)
  | app t u | pair t u => S (size t + size u)
  | rec _ n a b => S (size n + size a + size b)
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
        assert (Γ ,, tNat ,, A ⊢ cd b ⇛η cd b' : A)
          by (apply IH ; [ cbn in hk ; lia | assumption ]).
        cbn. eapply pred_eta_subst_two. 1,2: eassumption.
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

(** *** Parallel η-postponement (Theorem 10.4) *)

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

(** A term is β-normal when it has no β-reduct, that is, when it contains no
    β-redex. *)

Definition beta_normal (t : term) :=
  ∀ u, ¬ t →β u.

(** Lemma 10.5 *)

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

(** Lemma 10.6 *)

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

(** Theorem 10.7 *)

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
