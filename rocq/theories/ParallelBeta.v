(** * Properties of parallel β-reduction (Section 4.3, Lemmas 4.10 and 4.11) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require ParallelEta.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export ParallelEtaL := ParallelEta.Make L U.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Lemma 4.10 *)

(** Lemma 4.10(1): inversion on introductions and type formers. *)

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

(** Lemma 4.10(2): substitution. *)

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

(** ** Subject reduction (Lemma 4.11) *)

Section SubjectReduction.

Context `{HI : Injectivity}.

(** Lemma 4.11 *)
Lemma pred_beta_conv Γ l t t' T :
  Γ ⊢< l > t : T →
  t ⇛β t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht h. induction h in Γ, l, T, ht |- *.
  (* β-rules: the source weak-head reduces to the contractum, convertible by
     Lemma 2.12 *)
  16:{ destruct (app_lam_inv _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (-> & hs & hu & hT).
       eapply conv_trans. 1: (eapply red_w_conv ; [ exact ht | constructor ]).
       eapply conv_conv. 2: (apply conv_sym ; eassumption).
       eapply conv_tm_subst1. all: eauto. }
  16:{ destruct (pi1_pair_inv _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (-> & ha & hT).
       eapply conv_trans. 1: (eapply red_w_conv ; [ exact ht | constructor ]).
       eapply conv_conv. 2: (apply conv_sym ; eassumption). eauto. }
  16:{ destruct (pi2_pair_inv _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (-> & hb & hT).
       eapply conv_trans. 1: (eapply red_w_conv ; [ exact ht | constructor ]).
       eapply conv_conv. 2: (apply conv_sym ; eassumption). eauto. }
  all: pose proof ht as ht0 ; apply type_inv in ht ; inversion ht ; subst.
  all: try solve [ apply conv_refl ; assumption ].
  all: try solve [ eapply conv_conv ; [ econstructor ; eauto | apply conv_sym ; eassumption ] ].
  - (* first recursor β *)
    eapply conv_trans. 1: (eapply red_w_conv ; [ exact ht0 | constructor ]).
    eapply conv_conv. 2: (apply conv_sym ; eassumption). eauto.
  - (* second recursor β *)
    apply type_inv in t_Wt. inversion t_Wt. subst.
    assert (hn : Γ ⊢< lzero > t : Nat) by assumption.
    assert (hP' : Γ ,, (lzero , Nat) ⊢< lsucc l0 > P ≡ P' : Sort l0) by eauto.
    assert (htt : Γ ⊢< lzero > t ≡ t' : Nat) by eauto.
    assert (hrr : Γ ⊢< l0 > rec l0 P t a b ≡ rec l0 P' t' a' b' : P <[ t .. ]).
    { econstructor. all: eauto. }
    eapply conv_trans. 1: (eapply red_w_conv ; [ exact ht0 | constructor ]).
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply subst_conv.
    + eauto using validity_ty_ctx.
    + eapply conv_scons_alt. 1: apply substs_one ; exact htt.
      rasimpl. exact hrr.
    + eauto.
    + unfold psucc. asimpl. reflexivity.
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
  t ⇛β* t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht h. apply Operators_Properties.clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - apply conv_refl. assumption.
  - eapply conv_trans.
    + eapply pred_beta_conv. all: eassumption.
    + apply ih. eapply pred_beta_typing. all: eassumption.
Qed.


End SubjectReduction.


End Make.
