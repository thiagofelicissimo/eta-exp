(** * βη-reduction and conversion (Section 5.4, Definition 5.13 and Lemma 5.14) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require ParallelBeta.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export ParallelBetaL := ParallelBeta.Make L U.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

Definition trel := ctx → level → term → term → term → Prop.

(** The symmetric-transitive closure of a typed relation, at fixed context, level and
  type. *)
Definition stc (R : trel) Γ l T : relation term :=
  clos_trans term (λ t u, R Γ l t u T ∨ R Γ l u t T).

Lemma stc_step (R : trel) Γ l T t u :
  R Γ l t u T →
  stc R Γ l T t u.
Proof.
  intros h. apply t_step. left. assumption.
Qed.

Lemma stc_sym (R : trel) Γ l T t u :
  stc R Γ l T t u →
  stc R Γ l T u t.
Proof.
  induction 1 as [t u [h | h] | t v u _ ih1 _ ih2].
  - apply t_step. right. assumption.
  - apply t_step. left. assumption.
  - eapply t_trans. 1: exact ih2. exact ih1.
Qed.

(** A sequence of steps, forward or backward. *)
Lemma stc_rt1n (R : trel) Γ l T t u :
  stc R Γ l T t u →
  clos_refl_trans_1n term (λ a b, R Γ l a b T ∨ R Γ l b a T) t u.
Proof.
  intros h. apply clos_rt_rt1n. induction h.
  - apply rt_step. assumption.
  - eapply rt_trans. all: eassumption.
Qed.

(** ** βη-reduction (Definition 5.13)

  A β-step is a parallel β-reduction between convertible terms of type [T], and an
  η-step is a parallel η-expansion. *)

Definition tpbeta Γ l t u T : Prop :=
  Γ ⊢< l > t ≡ u : T ∧ t ⇛β u.

Notation "Γ ⊢< l > t ⇛β u : T" := (tpbeta Γ l t u T)
  (at level 50, l, t, u, T at next level).

Definition pred_be : trel :=
  λ Γ l t u T, Γ ⊢< l > t ⇛β u : T ∨ Γ ⊢< l > t ⇛η u : T.

Notation "Γ ⊢< l > t ⇛βη u : T" := (pred_be Γ l t u T)
  (at level 50, l, t, u, T at next level).

(** βη-equality, the symmetric-transitive closure of [⇛βη]. *)
Notation "Γ ⊢< l > t =βη u : T" := (stc pred_be Γ l T t u)
  (at level 50, l, t, u, T at next level).

(** Basic properties of [⇛βη] *)

Lemma pred_be_sound Γ l t u T :
  Γ ⊢< l > t ⇛βη u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros [[h _] | h].
  - assumption.
  - apply peta_conv_sound. assumption.
Qed.

Lemma pred_be_conv Γ l t u A B :
  Γ ⊢< l > t ⇛βη u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t ⇛βη u : B.
Proof.
  intros [[ht h] | h] hAB.
  - left. split. 2: assumption. eapply conv_conv. all: eassumption.
  - right. eapply peta_conv. all: eassumption.
Qed.

(** A step of [⇛βη] on one immediate subterm is a step on the whole term, by the
  compatibility rules of the parallel reductions, with reflexivity for the other
  immediate subterms, whose typing premises are in the context; an η-step on an
  annotation is a conversion. *)
Ltac pb_cong :=
  match goal with
  | h : pred_be _ _ _ _ _ |- pred_be _ _ _ _ _ =>
    destruct h as [[? ?] | ?] ; [
      left ; split ; [ econstructor ; eauto using conv_refl, validity_conv_left | constructor ; first [ assumption | apply pred_beta_refl ] ]
    | right ; econstructor ; first [ eassumption | apply peta_refl ; eassumption
        | apply conv_refl ; eassumption | apply peta_conv_sound ; eassumption ] ]
  end.

(** ** Congruence of βη-equality

  The congruence rules reducing all the immediate subterms, by reducing them one
  after the other. *)

Lemma stc_sound Γ l T t u :
  Γ ⊢< l > t =βη u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  induction 1 as [t u [h | h] | t v u _ ih1 _ ih2].
  - eapply pred_be_sound. eassumption.
  - apply conv_sym. eapply pred_be_sound. eassumption.
  - eapply conv_trans. all: eassumption.
Qed.

Lemma stc_typing Γ l T t u :
  Γ ⊢< l > t =βη u : T →
  Γ ⊢< l > u : T.
Proof.
  intros h. eapply validity_conv_right. eapply stc_sound. eassumption.
Qed.

(** βη-equality is reflexive on well-typed terms, by an η-step (Lemma 5.9(1)). *)
Lemma stc_refl Γ l t T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t =βη t : T.
Proof.
  intros h. apply stc_step. right. apply peta_refl. assumption.
Qed.

Lemma stc_conv Γ l A B t u :
  Γ ⊢< l > t =βη u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t =βη u : B.
Proof.
  intros h hAB. induction h as [t u [h | h] | t v u _ ih1 _ ih2].
  - apply t_step. left. eapply pred_be_conv. all: eassumption.
  - apply t_step. right. eapply pred_be_conv. all: eassumption.
  - eapply t_trans. all: eassumption.
Qed.

Lemma type_unique Γ l t A B :
  Γ ⊢< l > t : A →
  Γ ⊢< l > t : B →
  Γ ⊢< lsucc l > A ≡ B : Sort l.
Proof.
  intros h h'. destruct (type_sort_unique _ _ _ _ _ _ h h') as [hA _]. assumption.
Qed.

(** Lifting a sequence of steps of an immediate subterm [s] of a term [f s] of type
  [P s], after [equiv_red_ind] of typed-confluence: it suffices that [f] and [P]
  respect conversion, and that a step of [s] lifts to a step of [f s]. A backward step
  is lifted like a forward one, since its source is convertible to the original
  subterm. *)
Lemma stc_red_ind (P f : term → term) Γ' l' S Γ l s0 s1 :
  (∀ s s', Γ' ⊢< l' > s ≡ s' : S → Γ ⊢< l > f s : P s → Γ ⊢< l > f s' : P s') →
  (∀ s s', Γ' ⊢< l' > s ⇛βη s' : S → Γ ⊢< l > f s : P s → Γ ⊢< l > f s ⇛βη f s' : P s) →
  Γ' ⊢< l' > s0 =βη s1 : S →
  Γ ⊢< l > f s0 : P s0 →
  Γ ⊢< l > f s0 =βη f s1 : P s0.
Proof.
  intros hc hs h. induction h as [a b [hab | hba] | a b c h1 ih1 _ ih2]. all: intros ha.
  - apply stc_step. exact (hs _ _ hab ha).
  - pose proof (hc _ _ (conv_sym _ _ _ _ _ (pred_be_sound _ _ _ _ _ hba)) ha) as hb.
    pose proof (hs _ _ hba hb) as hf.
    apply stc_sym. apply stc_step. eapply pred_be_conv. 1: exact hf.
    eapply type_unique. 2: exact ha.
    eapply validity_conv_right. eapply pred_be_sound. exact hf.
  - assert (hb : Γ ⊢< l > f b : P b).
    { eapply hc. 2: exact ha. eapply stc_sound. exact h1. }
    eapply t_trans. 1: exact (ih1 ha).
    eapply stc_conv. 1: exact (ih2 hb).
    eapply type_unique. 1: exact hb.
    eapply validity_conv_right. eapply stc_sound. exact (ih1 ha).
Qed.

(** The two premises of [stc_red_ind] are shown by inversion of the typing of [f s],
  using [pb_cong] for steps. *)

Ltac inv_typing h := apply type_inv in h ; inversion h ; subst ; cbv beta in *.

Ltac lift_conv :=
  let s := fresh "s" in let s' := fresh "s'" in let hss := fresh "hss" in let hf := fresh "hf" in
  intros s s' hss hf ; inv_typing hf ;
  solve [ econstructor ;
    eauto 7 using validity_conv_right, validity_conv_left, ty_conv_ext, type_conv, conv_pi',
      conv_sigma', conv_refl, conv_sym, conv_subst1, conv_sort_refl_subst1, conv_psucc,
      validity_ty_ctx, typing ].

Ltac lift_step :=
  let s := fresh "s" in let s' := fresh "s'" in let hss := fresh "hss" in let hf := fresh "hf" in
  intros s s' hss hf ; inv_typing hf ;
  eapply pred_be_conv ; [ pb_cong | apply conv_sym ; assumption ].

(** The typing of the term before the lift, and the conversion between the type of
  the lift and the type of the whole sequence. *)

Ltac side_ty :=
  solve [ econstructor ; eauto 6 using stc_typing, type_conv, conv_pi', conv_sigma', conv_refl, stc_sound,
    conv_sort_refl_subst1, conv_subst1 ].

Ltac side_conv :=
  first
    [ apply conv_refl ; eapply validity_ty_ty ; side_ty
    | solve [ eauto 6 using conv_refl, conv_sym, conv_subst1, conv_sort_refl_subst1, stc_sound,
        conv_pi', conv_sigma', validity_conv_left, stc_typing ]
    | solve [ eapply conv_sort_refl_subst1 ; [ eassumption | eapply conv_pi1 ; eauto using conv_refl, conv_sym, stc_sound ] ]
    | solve [ apply conv_sym ; eapply conv_subst1 ; [ eapply stc_sound ; eassumption | eapply conv_pi1 ; eauto using conv_refl, stc_sound ] ] ].

(** [lift P f h] lifts the sequence [h] of steps of an immediate subterm [s] to
  [f s], of type [P s]. *)
Ltac lift_last P f h :=
  eapply stc_conv ;
  [ refine (stc_red_ind P f _ _ _ _ _ _ _ _ _ h _) ; [ lift_conv | lift_step | side_ty ] | side_conv ].

Ltac lift P f h := eapply t_trans ; [ lift_last P f h | ].

Lemma stc_succ Γ t t' :
  Γ ⊢< lzero > t =βη t' : Nat →
  Γ ⊢< lzero > succ t =βη succ t' : Nat.
Proof.
  intros h. induction h as [t t' [h | h] | t v t' _ ih1 _ ih2].
  - apply stc_step. pb_cong.
  - apply stc_sym. apply stc_step. pb_cong.
  - eapply t_trans. all: eassumption.
Qed.

Lemma stc_Pi Γ i j A B A' B' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lsucc i > A =βη A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B =βη B' : Sort j →
  Γ ⊢< lsucc (lmax i j) > Pi i j A B =βη Pi i j A' B' : Sort (lmax i j).
Proof.
  intros hA hB hAA hBB.
  lift (λ _ : term, Sort (lmax i j)) (λ x, Pi i j A x) hBB.
  lift_last (λ _ : term, Sort (lmax i j)) (λ x, Pi i j x B') hAA.
Qed.

Lemma stc_Sigma Γ i j A B A' B' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lsucc i > A =βη A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B =βη B' : Sort j →
  Γ ⊢< lsucc (lmax i j) > Sigma i j A B =βη Sigma i j A' B' : Sort (lmax i j).
Proof.
  intros hA hB hAA hBB.
  lift (λ _ : term, Sort (lmax i j)) (λ x, Sigma i j A x) hBB.
  lift_last (λ _ : term, Sort (lmax i j)) (λ x, Sigma i j x B') hAA.
Qed.

Lemma stc_lam Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ,, (i , A) ⊢< j > t : B →
  Γ ⊢< lsucc i > A =βη A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B =βη B' : Sort j →
  Γ ,, (i , A) ⊢< j > t =βη t' : B →
  Γ ⊢< lmax i j > lam i j A B t =βη lam i j A' B' t' : Pi i j A B.
Proof.
  intros hA hB ht hAA hBB htt.
  lift (λ _ : term, Pi i j A B) (λ x, lam i j A B x) htt.
  lift (λ x, Pi i j A x) (λ x, lam i j A x t') hBB.
  lift_last (λ x, Pi i j x B') (λ x, lam i j x B' t') hAA.
Qed.

Lemma stc_app Γ i j A B t u A' B' t' u' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ⊢< i > u : A →
  Γ ⊢< lsucc i > A =βη A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B =βη B' : Sort j →
  Γ ⊢< lmax i j > t =βη t' : Pi i j A B →
  Γ ⊢< i > u =βη u' : A →
  Γ ⊢< j > app i j A B t u =βη app i j A' B' t' u' : B <[ u .. ].
Proof.
  intros hA hB ht hu hAA hBB htt huu.
  lift (λ _ : term, B <[ u .. ]) (λ x, app i j A B x u) htt.
  lift (λ x, B <[ x .. ]) (λ x, app i j A B t' x) huu.
  lift (λ x, x <[ u' .. ]) (λ x, app i j A x t' u') hBB.
  lift_last (λ _ : term, B' <[ u' .. ]) (λ x, app i j x B' t' u') hAA.
Qed.

Lemma stc_pair Γ i j A B a b A' B' a' b' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< i > a : A →
  Γ ⊢< j > b : B <[ a .. ] →
  Γ ⊢< lsucc i > A =βη A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B =βη B' : Sort j →
  Γ ⊢< i > a =βη a' : A →
  Γ ⊢< j > b =βη b' : B <[ a .. ] →
  Γ ⊢< lmax i j > pair i j A B a b =βη pair i j A' B' a' b' : Sigma i j A B.
Proof.
  intros hA hB ha hb hAA hBB haa hbb.
  lift (λ _ : term, Sigma i j A B) (λ x, pair i j A B a x) hbb.
  lift (λ _ : term, Sigma i j A B) (λ x, pair i j A B x b') haa.
  lift (λ x, Sigma i j A x) (λ x, pair i j A x a' b') hBB.
  lift_last (λ x, Sigma i j x B') (λ x, pair i j x B' a' b') hAA.
Qed.

Lemma stc_pi1 Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  Γ ⊢< lsucc i > A =βη A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B =βη B' : Sort j →
  Γ ⊢< lmax i j > t =βη t' : Sigma i j A B →
  Γ ⊢< i > pi1 i j A B t =βη pi1 i j A' B' t' : A.
Proof.
  intros hA hB ht hAA hBB htt.
  lift (λ _ : term, A) (λ x, pi1 i j A B x) htt.
  lift (λ _ : term, A) (λ x, pi1 i j A x t') hBB.
  lift_last (λ x : term, x) (λ x, pi1 i j x B' t') hAA.
Qed.

Lemma stc_pi2 Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  Γ ⊢< lsucc i > A =βη A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B =βη B' : Sort j →
  Γ ⊢< lmax i j > t =βη t' : Sigma i j A B →
  Γ ⊢< j > pi2 i j A B t =βη pi2 i j A' B' t' : B <[ (pi1 i j A B t) .. ].
Proof.
  intros hA hB ht hAA hBB htt.
  lift (λ x, B <[ (pi1 i j A B x) .. ]) (λ x, pi2 i j A B x) htt.
  lift (λ x, x <[ (pi1 i j A x t') .. ]) (λ x, pi2 i j A x t') hBB.
  lift_last (λ x, B' <[ (pi1 i j x B' t') .. ]) (λ x, pi2 i j x B' t') hAA.
Qed.

Lemma stc_rec Γ l P t a b P' t' a' b' :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
  Γ ⊢< lzero > t : Nat →
  Γ ⊢< l > a : P <[ zero .. ] →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
  Γ ,, (lzero , Nat) ⊢< lsucc l > P =βη P' : Sort l →
  Γ ⊢< lzero > t =βη t' : Nat →
  Γ ⊢< l > a =βη a' : P <[ zero .. ] →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b =βη b' : P <[ psucc ] →
  Γ ⊢< l > rec l P t a b =βη rec l P' t' a' b' : P <[ t .. ].
Proof.
  intros hP ht ha hb hPP htt haa hbb.
  lift (λ x, P <[ x .. ]) (λ x, rec l P x a b) htt.
  lift (λ _ : term, P <[ t' .. ]) (λ x, rec l P t' x b) haa.
  lift (λ _ : term, P <[ t' .. ]) (λ x, rec l P t' a' x) hbb.
  lift_last (λ x, x <[ t' .. ]) (λ x, rec l x t' a' b') hPP.
Qed.

(** ** Conversion equals βη-equality (Lemma 5.14)

  By induction on conversion, using the congruence rules of βη-equality. *)

Lemma conv_convr_gen :
  (∀ Γ l t A, Γ ⊢< l > t : A → True) ∧
  (∀ Γ l t u A, Γ ⊢< l > t ≡ u : A → Γ ⊢< l > t =βη u : A).
Proof.
  apply typing_mutind. all: try solve [ intros ; exact I ].
  - (* Π *)
    intros. eapply stc_Pi. all: eauto using validity_conv_left.
  - (* λ *)
    intros. eapply stc_lam. all: eauto using validity_conv_left.
  - (* application *)
    intros. eapply stc_app. all: eauto using validity_conv_left.
  - (* Σ *)
    intros. eapply stc_Sigma. all: eauto using validity_conv_left.
  - (* pair *)
    intros. eapply stc_pair. all: eauto using validity_conv_left.
  - (* first projection *)
    intros. eapply stc_pi1. all: eauto using validity_conv_left.
  - (* second projection *)
    intros. eapply stc_pi2. all: eauto using validity_conv_left.
  - (* successor *)
    intros. eapply stc_succ. assumption.
  - (* recursor *)
    intros. eapply stc_rec. all: eauto using validity_conv_left.
  - (* functional β *)
    intros. apply stc_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_beta. all: eassumption.
  - (* first projection β *)
    intros. apply stc_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_pi1pair. all: eassumption.
  - (* second projection β *)
    intros. apply stc_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_pi2pair. all: eassumption.
  - (* first recursor β *)
    intros. apply stc_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_rec_zero. all: eassumption.
  - (* second recursor β *)
    intros. apply stc_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_rec_succ. all: eassumption.
  - (* η for Π *)
    intros Γ i j A B t hA _ hB _ ht _. apply stc_step. right.
    eapply (peta_expand _ _ _ _ _ (Pi i j A B)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. all: assumption.
  - (* η for Σ *)
    intros Γ i j A B t hA _ hB _ ht _. apply stc_step. right.
    eapply (peta_expand _ _ _ _ _ (Sigma i j A B)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. all: assumption.
  - (* η for the unit type *)
    intros Γ l t hon ht _. apply stc_step. right.
    eapply (peta_expand _ _ _ _ _ (Unit l)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. 1: assumption. eauto using validity_ty_ctx.
  - (* reflexivity *)
    intros. apply stc_refl. assumption.
  - (* symmetry *)
    intros. apply stc_sym. assumption.
  - (* transitivity *)
    intros. eapply t_trans. all: eassumption.
  - (* conversion *)
    intros. eapply stc_conv. all: eassumption.
Qed.

(** Lemma 5.14 *)
Lemma conv_convr Γ l t u T :
  Γ ⊢< l > t ≡ u : T ↔ Γ ⊢< l > t =βη u : T.
Proof.
  split.
  - apply conv_convr_gen.
  - apply stc_sound.
Qed.

End Make.
