(** * Comparing long normal forms up to erasure (Section 3.4, proved in Section 4.5) *)

From Stdlib Require Import Utf8 List Arith Lia.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require NegativeTypes.

Module Make (Import L : Levels).

Include NegativeTypes.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Erasure (Definition 3.5)

  Erased terms have no type and level annotations on abstractions, applications, pairs,
  projections and on [star], but keep the levels of type formers and the motives of
  recursors, with their levels. *)

Inductive eterm : Type :=
| evar : nat → eterm
| eSort : level → eterm
| ePi : level → level → eterm → eterm → eterm
| elam : eterm → eterm
| eapp : eterm → eterm → eterm
| eSigma : level → level → eterm → eterm → eterm
| epair : eterm → eterm → eterm
| epi1 : eterm → eterm
| epi2 : eterm → eterm
| eUnit : level → eterm
| estar : eterm
| eNat : eterm
| ezero : eterm
| esucc : eterm → eterm
| erec : level → eterm → eterm → eterm → eterm → eterm.

Fixpoint erase (t : term) : eterm :=
  match t with
  | var x => evar x
  | Sort l => eSort l
  | Pi i j A B => ePi i j (erase A) (erase B)
  | lam _ _ _ _ t => elam (erase t)
  | app _ _ _ _ t u => eapp (erase t) (erase u)
  | Sigma i j A B => eSigma i j (erase A) (erase B)
  | pair _ _ _ _ a b => epair (erase a) (erase b)
  | pi1 _ _ _ _ t => epi1 (erase t)
  | pi2 _ _ _ _ t => epi2 (erase t)
  | Unit l => eUnit l
  | star _ => estar
  | Nat => eNat
  | zero => ezero
  | succ t => esucc (erase t)
  | rec l P t a b => erec l (erase P) (erase t) (erase a) (erase b)
  end.

(** ** Proposition 3.6 *)

Lemma erase_spine n n' :
  spine n →
  erase n = erase n' →
  spine n'.
Proof.
  intros hs. induction hs in n' |- *.
  all: destruct n' ; cbn ; intro e ; try discriminate.
  all: inversion e.
  all: constructor ; eauto.
Qed.

Section Erasure.

Context `{Injectivity}.

Ltac erase_inv :=
  match goal with
  | e : erase ?t = _ |- _ => destruct t ; cbn in e ; try discriminate e ; try injection e as ; subst
  end.

Lemma erase_nf_ne :
  (∀ Γ l v T, Γ ⊢nf< l > v : T →
    ∀ v', Γ ⊢nf< l > v' : T → erase v = erase v' → Γ ⊢< l > v ≡ v' : T) ∧
  (∀ Γ l n T, Γ ⊢ne< l > n : T →
    ∀ l' n' T', Γ ⊢ne< l' > n' : T' → erase n = erase n' →
    Γ ⊢< l > n ≡ n' : T ∧ l = l' ∧ Γ ⊢< lsucc l > T ≡ T' : Sort l).
Proof.
  apply nf_mutind.
  - (* universe *)
    intros Γ l hΓ v' hv' e. symmetry in e. erase_inv.
    apply conv_refl. constructor. assumption.
  - (* Π *)
    intros Γ i j A B hA ihA hB ihB v' hv' e. symmetry in e. erase_inv.
    nf_invert hv'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ v'1 : Sort i) by (apply ihA ; auto).
    econstructor ; eauto using validity_conv_left, nf_typing, ne_typing, typing.
    apply ihB. 2: auto.
    eapply nf_conv_ctx. 1: eassumption.
    apply ctx_conv_ext. apply conv_sym. assumption.
  - (* Σ *)
    intros Γ i j A B hA ihA hB ihB v' hv' e. symmetry in e. erase_inv.
    nf_invert hv'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ v'1 : Sort i) by (apply ihA ; auto).
    econstructor ; eauto using validity_conv_left, nf_typing, ne_typing, typing.
    apply ihB. 2: auto.
    eapply nf_conv_ctx. 1: eassumption.
    apply ctx_conv_ext. apply conv_sym. assumption.
  - (* unit type *)
    intros Γ l hΓ v' hv' e. symmetry in e. erase_inv.
    apply conv_refl. constructor. assumption.
  - (* natural numbers *)
    intros Γ hΓ v' hv' e. symmetry in e. erase_inv.
    apply conv_refl. constructor. assumption.
  - (* star *)
    intros Γ l hΓ v' hv' e. symmetry in e. erase_inv.
    nf_invert hv'.
    apply conv_refl. constructor. assumption.
  - (* zero *)
    intros Γ hΓ v' hv' e. symmetry in e. erase_inv.
    apply conv_refl. constructor. assumption.
  - (* successor *)
    intros Γ v hv ih v' hv' e. symmetry in e. erase_inv.
    nf_invert hv'.
    constructor. apply ih. all: auto.
  - (* λ *)
    intros Γ i j A B w hA hB hw ih v' hv' e. symmetry in e. erase_inv.
    nf_invert hv'.
    rename l into i', l0 into j'.
    match goal with
    | h : Γ ⊢< lsucc (lmax i' j') > Pi i j A B ≡ Pi i' j' ?A' ?B' : Sort (lmax i' j') |- _ =>
      destruct (pi_inj _ _ _ _ _ _ _ _ _ _ h) as (-> & -> & hAA & hBB)
    end.
    econstructor ; eauto using validity_conv_left, nf_typing, ne_typing, typing.
    apply ih. 2: auto.
    eapply nf_conv_ctx. 2: (apply ctx_conv_ext ; apply conv_sym ; eassumption).
    eapply nf_conv. 1: eassumption.
    apply conv_sym. eapply conv_conv_ext. 1: eassumption. assumption.
  - (* pair *)
    intros Γ i j A B a b hA hB ha iha hb ihb v' hv' e. symmetry in e. erase_inv.
    nf_invert hv'.
    rename l into i', l0 into j'.
    match goal with
    | h : Γ ⊢< lsucc (lmax i' j') > Sigma i j A B ≡ Sigma i' j' ?A' ?B' : Sort (lmax i' j') |- _ =>
      destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ h) as (-> & -> & hAA & hBB)
    end.
    assert (haa : Γ ⊢< i' > a ≡ v'3 : A).
    { apply iha. 2: auto. eapply nf_conv. 1: eassumption. apply conv_sym. assumption. }
    econstructor ; eauto using validity_conv_left, nf_typing, ne_typing, typing.
    apply ihb. 2: auto.
    eapply nf_conv. 1: eassumption.
    apply conv_sym. eapply conv_subst1. 1: eassumption.
    assumption.
  - (* neutral *)
    intros Γ l n T hn ihn hT v' hv' e.
    pose proof (erase_spine _ _ (ne_spine _ _ _ _ hn) e) as hs.
    destruct (nf_inv_spine _ _ _ _ hv' hs) as (T0 & hn' & hTT0 & _).
    destruct (ihn _ _ _ hn' e) as (h & _ & _).
    assumption.
  - (* conversion *)
    intros Γ l v T T' hv ih hT v' hv' e.
    eapply conv_conv. 2: eassumption.
    apply ih. 2: assumption.
    eapply nf_conv. 1: eassumption. apply conv_sym. assumption.
  - (* variable *)
    intros Γ x l A hΓ hx l' n' T' hn' e. symmetry in e. erase_inv.
    apply ne_inv in hn'. inversion hn'. subst.
    match goal with
    | h : Γ ∋< l' > _ : ?A' |- _ =>
      destruct (var_unique _ _ _ _ _ _ hx h) as (-> & ->)
    end.
    split. 2: split.
    + econstructor ; eauto using validity_conv_left, nf_typing, ne_typing, typing.
    + reflexivity.
    + apply conv_sym. assumption.
  - (* application *)
    intros Γ i j A B n w hA hB hn ihn hw ihw l' n' T' hn' e. symmetry in e. erase_inv.
    apply ne_inv in hn'. inversion hn'. subst.
    rename l into i', l0 into j'.
    match goal with
    | h : Γ ⊢ne< lmax i' j' > ?m : Pi i' j' ?A' ?B' |- _ =>
      destruct (ihn _ _ _ h ltac:(auto)) as (hnn & el & hPi)
    end.
    rewrite el in hPi.
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPi) as (-> & -> & hAA & hBB).
    assert (hww : Γ ⊢< i' > w ≡ n'4 : A).
    { apply ihw. 2: auto. eapply nf_conv. 1: eassumption. apply conv_sym. assumption. }
    split. 2: split.
    + econstructor ; eauto using validity_conv_left, nf_typing, ne_typing, typing.
    + reflexivity.
    + eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1. 1: eassumption. assumption.
  - (* first projection *)
    intros Γ i j A B n hA hB hn ihn l' n' T' hn' e. symmetry in e. erase_inv.
    apply ne_inv in hn'. inversion hn'. subst.
    rename l into i', l0 into j'.
    match goal with
    | h : Γ ⊢ne< lmax i' j' > ?m : Sigma i' j' ?A' ?B' |- _ =>
      destruct (ihn _ _ _ h ltac:(auto)) as (hnn & el & hSig)
    end.
    rewrite el in hSig.
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (-> & -> & hAA & hBB).
    split. 2: split.
    + econstructor ; eauto using validity_conv_left, nf_typing, ne_typing, typing.
    + reflexivity.
    + eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
  - (* second projection *)
    intros Γ i j A B n hA hB hn ihn l' n' T' hn' e. symmetry in e. erase_inv.
    apply ne_inv in hn'. inversion hn'. subst.
    rename l into i', l0 into j'.
    match goal with
    | h : Γ ⊢ne< lmax i' j' > ?m : Sigma i' j' ?A' ?B' |- _ =>
      destruct (ihn _ _ _ h ltac:(auto)) as (hnn & el & hSig)
    end.
    rewrite el in hSig.
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (-> & -> & hAA & hBB).
    assert (hp : Γ ⊢< i' > pi1 i' j' A B n ≡ pi1 i' j' n'1 n'2 n'3 : A) by (econstructor ; eauto using validity_conv_left, nf_typing, ne_typing, typing).
    split. 2: split.
    + econstructor ; eauto using validity_conv_left, nf_typing, ne_typing, typing.
    + reflexivity.
    + eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1. 1: eassumption. assumption.
  - (* recursor *)
    intros Γ l P n w1 w2 hP ihP hn ihn hw1 ihw1 hw2 ihw2 l' n' T' hn' e. symmetry in e. erase_inv.
    apply ne_inv in hn'. inversion hn'. subst.
    assert (hPP : Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ n'1 : Sort l) by (apply ihP ; auto).
    assert (hPc : Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ n'1 : Sort l) by assumption.
    match goal with
    | h : Γ ⊢ne< lzero > n'2 : Nat |- _ =>
      destruct (ihn _ _ _ h ltac:(auto)) as (hnn & _ & _)
    end.
    split. 2: split.
    + econstructor ; eauto using validity_conv_left, nf_typing, ne_typing, typing.
      * apply ihw1. 2: auto.
        eapply nf_conv. 1: eassumption.
        apply conv_sym. eapply conv_subst1. 1: eassumption.
        apply conv_refl. constructor. eauto using validity_ty_ctx, nf_typing.
      * apply ihw2. 2: auto.
        eapply nf_conv_ctx. 2: (apply ctx_conv_ext ; apply conv_sym ; eassumption).
        eapply nf_conv. 1: eassumption.
        apply conv_sym. eapply conv_conv_ext. 2: eassumption. apply conv_psucc. assumption.
    + reflexivity.
    + eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1. 1: eassumption. assumption.
  - (* conversion *)
    intros Γ l n T T'' hn ihn hT l' n' T' hn' e.
    destruct (ihn _ _ _ hn' e) as (h & -> & hTT).
    split. 2: split.
    + eapply conv_conv. all: eassumption.
    + reflexivity.
    + eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
Qed.

(** Proposition 3.6(1) *)
Lemma erase_nf Γ l v v' T :
  Γ ⊢nf< l > v : T →
  Γ ⊢nf< l > v' : T →
  erase v = erase v' →
  Γ ⊢< l > v ≡ v' : T.
Proof.
  intros. eapply (proj1 erase_nf_ne). all: eassumption.
Qed.

(** Proposition 3.6(2) *)
Lemma erase_ne Γ l l' n n' T T' :
  Γ ⊢ne< l > n : T →
  Γ ⊢ne< l' > n' : T' →
  erase n = erase n' →
  Γ ⊢< l > n ≡ n' : T ∧ l = l' ∧ Γ ⊢< lsucc l > T ≡ T' : Sort l.
Proof.
  intros. eapply (proj2 erase_nf_ne). all: eassumption.
Qed.

End Erasure.

End Make.
