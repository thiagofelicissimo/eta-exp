(** * βη-reduction and conversion (Section 4.5: Definition 4.11 and Lemma 4.12) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require Reduction.

Module Make (Import L : Levels).

Include Reduction.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

Definition trel := ctx → level → term → term → term → Prop.

(** The reflexive-transitive closure of a typed relation, at fixed context, level and
  type. *)
Definition rtc (R : trel) Γ l T : relation term :=
  clos_refl_trans term (λ t u, R Γ l t u T).

(** The reflexive-symmetric-transitive closure of a typed relation, at fixed context,
  level and type. *)
Definition rstc (R : trel) Γ l T : relation term :=
  clos_refl_sym_trans term (λ t u, R Γ l t u T).

(** ** βη-reduction (Definition 4.11)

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

Notation "Γ ⊢< l > t ⇛βη* u : T" := (rtc pred_be Γ l T t u)
  (at level 50, l, t, u, T at next level).

(** The reflexive-symmetric-transitive closure, at fixed context, level and type. *)
Definition convr Γ l T : relation term := rstc pred_be Γ l T.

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
  congruence rules of the parallel reductions, with reflexivity for the other
  immediate subterms, whose typing premises are in the context. *)
Ltac pb_cong :=
  match goal with
  | h : pred_be _ _ _ _ _ |- pred_be _ _ _ _ _ =>
    destruct h as [[? ?] | ?] ; [
      left ; split ; [ econstructor ; eauto using conv_refl, validity_conv_left | constructor ; first [ assumption | apply pred_beta_refl ] ]
    | right ; econstructor ; first [ eassumption | apply peta_refl ; eassumption ] ]
  end.

Lemma rtc_be_sound Γ l T t u :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ⇛βη* u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - apply conv_refl. assumption.
  - eapply conv_trans. 1: (eapply pred_be_sound ; eassumption).
    apply ih. eapply validity_conv_right. eapply pred_be_sound. eassumption.
Qed.

(** ** Congruence of the equivalence closure of [⇛βη]

  The congruence rules reducing all the immediate subterms, by reducing them one
  after the other. *)

Lemma rstc_sound_gen Γ l T t0 t u :
  Γ ⊢< l > t0 ≡ t : T →
  rstc pred_be Γ l T t u →
  Γ ⊢< l > t0 ≡ u : T.
Proof.
  intros h0 h. apply clos_rst_rst1n_iff in h.
  induction h as [| t t1 u [h1 | h1] h ih] in h0 |- *.
  - assumption.
  - apply ih. eapply conv_trans. 1: eassumption. eapply pred_be_sound. eassumption.
  - apply ih. eapply conv_trans. 1: eassumption. apply conv_sym. eapply pred_be_sound. eassumption.
Qed.

Lemma rstc_sound Γ l T t u :
  Γ ⊢< l > t : T →
  rstc pred_be Γ l T t u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. eapply rstc_sound_gen. 2: eassumption. apply conv_refl. assumption.
Qed.

Lemma rstc_typing Γ l T t u :
  Γ ⊢< l > t : T →
  rstc pred_be Γ l T t u →
  Γ ⊢< l > u : T.
Proof.
  intros. eapply validity_conv_right. eapply rstc_sound. all: eassumption.
Qed.

Lemma rstc_conv Γ l A B t u :
  rstc pred_be Γ l A t u →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  rstc pred_be Γ l B t u.
Proof.
  intros h hAB. induction h.
  - apply rst_step. eapply pred_be_conv. all: eassumption.
  - apply rst_refl.
  - apply rst_sym. assumption.
  - eapply rst_trans. all: eassumption.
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
Lemma rstc_red_ind (P f : term → term) Γ' l' S Γ l s0 s1 :
  (∀ s s', Γ' ⊢< l' > s ≡ s' : S → Γ ⊢< l > f s : P s → Γ ⊢< l > f s' : P s') →
  (∀ s s', Γ' ⊢< l' > s ⇛βη s' : S → Γ ⊢< l > f s : P s → Γ ⊢< l > f s ⇛βη f s' : P s) →
  rstc pred_be Γ' l' S s0 s1 →
  Γ ⊢< l > f s0 : P s0 →
  rstc pred_be Γ l (P s0) (f s0) (f s1).
Proof.
  intros hc hs h. apply clos_rst_rst1n_iff in h.
  induction h as [| a b c [hab | hba] h ih]. all: intros ha.
  - apply rst_refl.
  - pose proof (hs _ _ hab ha) as hf.
    pose proof (hc _ _ (pred_be_sound _ _ _ _ _ hab) ha) as hb.
    eapply rst_trans. 1: (apply rst_step ; exact hf).
    eapply rstc_conv. 1: exact (ih hb).
    eapply type_unique. 1: exact hb.
    eapply validity_conv_right. eapply pred_be_sound. exact hf.
  - pose proof (hc _ _ (conv_sym _ _ _ _ _ (pred_be_sound _ _ _ _ _ hba)) ha) as hb.
    pose proof (hs _ _ hba hb) as hf.
    assert (hP : Γ ⊢< lsucc l > P b ≡ P a : Sort l).
    { eapply type_unique. 2: exact ha.
      eapply validity_conv_right. eapply pred_be_sound. exact hf. }
    eapply rst_trans.
    + apply rst_sym. apply rst_step. eapply (pred_be_conv _ _ _ _ _ _ hf). exact hP.
    + eapply rstc_conv. 1: exact (ih hb). exact hP.
Qed.

(** The two premises of [rstc_red_ind] are shown by inversion of the typing of [f s],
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
  solve [ econstructor ; eauto 6 using rstc_typing, type_conv, conv_pi', conv_sigma', conv_refl, rstc_sound,
    conv_sort_refl_subst1, conv_subst1 ].

Ltac side_conv :=
  first
    [ apply conv_refl ; eapply validity_ty_ty ; side_ty
    | solve [ eauto 6 using conv_refl, conv_sym, conv_subst1, conv_sort_refl_subst1, rstc_sound,
        conv_pi', conv_sigma', validity_conv_left, rstc_typing ]
    | solve [ eapply conv_sort_refl_subst1 ; [ eassumption | eapply conv_pi1 ; eauto using conv_refl, conv_sym, rstc_sound ] ]
    | solve [ apply conv_sym ; eapply conv_subst1 ; [ eapply rstc_sound ; eassumption | eapply conv_pi1 ; eauto using conv_refl, rstc_sound ] ] ].

(** [lift P f h] lifts the sequence [h] of steps of an immediate subterm [s] to
  [f s], of type [P s]. *)
Ltac lift P f h :=
  eapply rst_trans ;
  [ eapply rstc_conv ;
    [ refine (rstc_red_ind P f _ _ _ _ _ _ _ _ _ h _) ; [ lift_conv | lift_step | side_ty ] | side_conv ]
  | ].

Lemma rstc_succ Γ t t' :
  rstc pred_be Γ lzero Nat t t' →
  rstc pred_be Γ lzero Nat (succ t) (succ t').
Proof.
  intros h. induction h.
  - apply rst_step. pb_cong.
  - apply rst_refl.
  - apply rst_sym. assumption.
  - eapply rst_trans. all: eassumption.
Qed.

Lemma rstc_Pi Γ i j A B A' B' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ (lsucc (lmax i j)) (Sort (lmax i j)) (Pi i j A B) (Pi i j A' B').
Proof.
  intros hA hB hAA hBB.
  lift (λ _ : term, Sort (lmax i j)) (λ x, Pi i j A x) hBB.
  lift (λ _ : term, Sort (lmax i j)) (λ x, Pi i j x B') hAA.
  apply rst_refl.
Qed.

Lemma rstc_Sigma Γ i j A B A' B' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ (lsucc (lmax i j)) (Sort (lmax i j)) (Sigma i j A B) (Sigma i j A' B').
Proof.
  intros hA hB hAA hBB.
  lift (λ _ : term, Sort (lmax i j)) (λ x, Sigma i j A x) hBB.
  lift (λ _ : term, Sort (lmax i j)) (λ x, Sigma i j x B') hAA.
  apply rst_refl.
Qed.

Lemma rstc_lam Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ,, (i , A) ⊢< j > t : B →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be (Γ ,, (i , A)) j B t t' →
  rstc pred_be Γ (lmax i j) (Pi i j A B) (lam i j A B t) (lam i j A' B' t').
Proof.
  intros hA hB ht hAA hBB htt.
  lift (λ _ : term, Pi i j A B) (λ x, lam i j A B x) htt.
  lift (λ x, Pi i j A x) (λ x, lam i j A x t') hBB.
  lift (λ x, Pi i j x B') (λ x, lam i j x B' t') hAA.
  apply rst_refl.
Qed.

Lemma rstc_app Γ i j A B t u A' B' t' u' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ⊢< i > u : A →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ (lmax i j) (Pi i j A B) t t' →
  rstc pred_be Γ i A u u' →
  rstc pred_be Γ j (B <[ u .. ]) (app i j A B t u) (app i j A' B' t' u').
Proof.
  intros hA hB ht hu hAA hBB htt huu.
  lift (λ _ : term, B <[ u .. ]) (λ x, app i j A B x u) htt.
  lift (λ x, B <[ x .. ]) (λ x, app i j A B t' x) huu.
  lift (λ x, x <[ u' .. ]) (λ x, app i j A x t' u') hBB.
  lift (λ _ : term, B' <[ u' .. ]) (λ x, app i j x B' t' u') hAA.
  apply rst_refl.
Qed.

Lemma rstc_pair Γ i j A B a b A' B' a' b' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< i > a : A →
  Γ ⊢< j > b : B <[ a .. ] →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ i A a a' →
  rstc pred_be Γ j (B <[ a .. ]) b b' →
  rstc pred_be Γ (lmax i j) (Sigma i j A B) (pair i j A B a b) (pair i j A' B' a' b').
Proof.
  intros hA hB ha hb hAA hBB haa hbb.
  lift (λ _ : term, Sigma i j A B) (λ x, pair i j A B a x) hbb.
  lift (λ _ : term, Sigma i j A B) (λ x, pair i j A B x b') haa.
  lift (λ x, Sigma i j A x) (λ x, pair i j A x a' b') hBB.
  lift (λ x, Sigma i j x B') (λ x, pair i j x B' a' b') hAA.
  apply rst_refl.
Qed.

Lemma rstc_pi1 Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ (lmax i j) (Sigma i j A B) t t' →
  rstc pred_be Γ i A (pi1 i j A B t) (pi1 i j A' B' t').
Proof.
  intros hA hB ht hAA hBB htt.
  lift (λ _ : term, A) (λ x, pi1 i j A B x) htt.
  lift (λ _ : term, A) (λ x, pi1 i j A x t') hBB.
  lift (λ x : term, x) (λ x, pi1 i j x B' t') hAA.
  apply rst_refl.
Qed.

Lemma rstc_pi2 Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ (lmax i j) (Sigma i j A B) t t' →
  rstc pred_be Γ j (B <[ (pi1 i j A B t) .. ]) (pi2 i j A B t) (pi2 i j A' B' t').
Proof.
  intros hA hB ht hAA hBB htt.
  lift (λ x, B <[ (pi1 i j A B x) .. ]) (λ x, pi2 i j A B x) htt.
  lift (λ x, x <[ (pi1 i j A x t') .. ]) (λ x, pi2 i j A x t') hBB.
  lift (λ x, B' <[ (pi1 i j x B' t') .. ]) (λ x, pi2 i j x B' t') hAA.
  apply rst_refl.
Qed.

Lemma rstc_rec Γ l P t a b P' t' a' b' :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
  Γ ⊢< lzero > t : Nat →
  Γ ⊢< l > a : P <[ zero .. ] →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
  rstc pred_be (Γ ,, (lzero , Nat)) (lsucc l) (Sort l) P P' →
  rstc pred_be Γ lzero Nat t t' →
  rstc pred_be Γ l (P <[ zero .. ]) a a' →
  rstc pred_be (Γ ,, (lzero , Nat) ,, (l , P)) l (P <[ psucc ]) b b' →
  rstc pred_be Γ l (P <[ t .. ]) (rec l P t a b) (rec l P' t' a' b').
Proof.
  intros hP ht ha hb hPP htt haa hbb.
  lift (λ x, P <[ x .. ]) (λ x, rec l P x a b) htt.
  lift (λ _ : term, P <[ t' .. ]) (λ x, rec l P t' x b) haa.
  lift (λ _ : term, P <[ t' .. ]) (λ x, rec l P t' a' x) hbb.
  lift (λ x, x <[ t' .. ]) (λ x, rec l x t' a' b') hPP.
  apply rst_refl.
Qed.

(** ** Conversion is the equivalence closure of βη-reduction (Lemma 4.12)

  By induction on conversion, using the congruence rules of the
  equivalence closure of [⇛βη]. *)

Lemma conv_convr_gen :
  (∀ Γ l t A, Γ ⊢< l > t : A → True) ∧
  (∀ Γ l t u A, Γ ⊢< l > t ≡ u : A → convr Γ l A t u).
Proof.
  apply typing_mutind. all: try solve [ intros ; exact I ].
  - (* Π *)
    intros. eapply rstc_Pi. all: eauto using validity_conv_left.
  - (* λ *)
    intros. eapply rstc_lam. all: eauto using validity_conv_left.
  - (* application *)
    intros. eapply rstc_app. all: eauto using validity_conv_left.
  - (* Σ *)
    intros. eapply rstc_Sigma. all: eauto using validity_conv_left.
  - (* pair *)
    intros. eapply rstc_pair. all: eauto using validity_conv_left.
  - (* first projection *)
    intros. eapply rstc_pi1. all: eauto using validity_conv_left.
  - (* second projection *)
    intros. eapply rstc_pi2. all: eauto using validity_conv_left.
  - (* successor *)
    intros. eapply rstc_succ. assumption.
  - (* recursor *)
    intros. eapply rstc_rec. all: eauto using validity_conv_left.
  - (* functional β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_beta. all: eassumption.
  - (* first projection β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_pi1pair. all: eassumption.
  - (* second projection β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_pi2pair. all: eassumption.
  - (* first recursor β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_rec_zero. all: eassumption.
  - (* second recursor β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_rec_succ. all: eassumption.
  - (* η for Π *)
    intros Γ i j A B t hA _ hB _ ht _. apply rst_step. right.
    eapply (peta_expand _ _ _ _ _ (Pi i j A B)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. all: assumption.
  - (* η for Σ *)
    intros Γ i j A B t hA _ hB _ ht _. apply rst_step. right.
    eapply (peta_expand _ _ _ _ _ (Sigma i j A B)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. all: assumption.
  - (* η for the unit type *)
    intros Γ l t ht _. apply rst_step. right.
    eapply (peta_expand _ _ _ _ _ (Unit l)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. eauto using validity_ty_ctx.
  - (* reflexivity *)
    intros. apply rst_refl.
  - (* symmetry *)
    intros. apply rst_sym. assumption.
  - (* transitivity *)
    intros. eapply rst_trans. all: eassumption.
  - (* conversion *)
    intros. eapply rstc_conv. all: eassumption.
Qed.

(** Lemma 4.12 *)
Lemma conv_convr Γ l t u T :
  Γ ⊢< l > t ≡ u : T ↔ Γ ⊢< l > t : T ∧ convr Γ l T t u.
Proof.
  split.
  - intros h. split. 1: eauto using validity_conv_left.
    apply conv_convr_gen. assumption.
  - intros [ht h]. eapply rstc_sound. all: eassumption.
Qed.

End Make.
