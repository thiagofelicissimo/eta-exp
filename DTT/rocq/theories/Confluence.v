(** * Confluence (Section 9) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl AbstractRewriting Levels.
From DTT Require Commutation.

Module Make (Import L : Levels).

Include Commutation.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** βη-reduction (Definition 9.4) *)

Definition red_be : trel :=
  λ Γ l t u T, (Γ ⊢< l > t : T ∧ t →β u) ∨ Γ ⊢< l > t →η u : T.

Notation "Γ ⊢< l > t →βη u : T" := (red_be Γ l t u T)
  (at level 50, l, t, u, T at next level).

Notation "Γ ⊢< l > t →βη* u : T" := (rtc red_be Γ l T t u)
  (at level 50, l, t, u, T at next level).

(** The reflexive-symmetric-transitive closure, at fixed context, level and type. *)
Definition convr Γ l T : relation term :=
  clos_refl_sym_trans term (λ t u, Γ ⊢< l > t →βη u : T).

(** Typed parallel β-reduction (Definition 9.5): [t ⇛β u] between convertible terms of type
  [T]. *)
Definition tpbeta Γ l t u T : Prop :=
  Γ ⊢< l > t ≡ u : T ∧ t ⇛β u.

Notation "Γ ⊢< l > t ⇛β u : T" := (tpbeta Γ l t u T)
  (at level 50, l, t, u, T at next level).

(** The union of the two parallel reductions (Definition 9.5). *)
Definition pred_be : trel :=
  λ Γ l t u T, Γ ⊢< l > t ⇛β u : T ∨ Γ ⊢< l > t ⇛η u : T.

Section Confluence.

Context `{HI : Injectivity}.

(** Basic properties of [→βη] *)

Lemma red_be_sound Γ l t u T :
  Γ ⊢< l > t →βη u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros [[ht h] | h].
  - eapply red_beta_star_conv. 1: eassumption. apply rt_step. assumption.
  - apply red_eta_conv. assumption.
Qed.

Lemma red_be_conv Γ l t u A B :
  Γ ⊢< l > t →βη u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t →βη u : B.
Proof.
  intros [[ht h] | h] hAB.
  - left. split. 2: assumption. eapply type_conv. all: eassumption.
  - right. eapply eta_conv. all: eassumption.
Qed.

Lemma red_be_ctx Γ Δ l t u T :
  Γ ⊢< l > t →βη u : T →
  ⊢ Γ ≡ Δ →
  Δ ⊢< l > t →βη u : T.
Proof.
  intros [[ht h] | h] hc.
  - left. split. 2: assumption. eapply conv_in_ctx_ty. all: eassumption.
  - right. eapply red_eta_conv_ctx. all: eassumption.
Qed.

(** The congruence rules of [→βη], in the form of [Congruence.v]. *)
Ltac red_be_cong :=
  intros ;
  match goal with
  | h : red_be _ _ _ _ _ |- _ =>
    destruct h as [[? ?] | ?] ; [
      left ; split ; [ econstructor ; eassumption | constructor ; assumption ]
    | right ; econstructor ; eassumption ]
  end.

Ltac be_rtc_cong lem :=
  eapply lem ;
  [ apply red_be_sound | apply red_be_conv | apply red_be_ctx | .. ] ;
  try solve [ red_be_cong ].

Lemma red_beta_red_be Γ l t u T :
  Γ ⊢< l > t : T →
  t →β* u →
  Γ ⊢< l > t →βη* u : T.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h.
  induction h.
  - apply rt_refl.
  - eapply rt_trans.
    + apply rt_step. left. split. all: eassumption.
    + apply IHh. eapply pred_beta_typing. 1: eassumption.
      apply red_beta_pred_beta. assumption.
Qed.

Lemma red_eta_red_be Γ l t u T :
  rtc red_eta Γ l T t u →
  Γ ⊢< l > t →βη* u : T.
Proof.
  intros h. induction h.
  - apply rt_step. right. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

(** ** Confluence (Theorem 9.6) *)

Lemma pred_be_red_be Γ l t u T :
  pred_be Γ l t u T →
  Γ ⊢< l > t →βη* u : T.
Proof.
  intros [[ht h] | h].
  - apply red_beta_red_be. 1: (eapply validity_conv_left ; eassumption).
    apply pred_beta_red_beta_star. assumption.
  - apply red_eta_red_be. apply peta_red_eta. assumption.
Qed.

Lemma red_be_pred_be Γ l t u T :
  Γ ⊢< l > t →βη u : T →
  pred_be Γ l t u T.
Proof.
  intros [[ht h] | h].
  - apply red_beta_pred_beta in h. left. split. 2: assumption.
    eapply pred_beta_conv. all: eassumption.
  - right. apply red_eta_peta. assumption.
Qed.

(** Theorem 9.6 *)
Theorem confluence Γ l T t t1 t2 :
  Γ ⊢< l > t →βη* t1 : T →
  Γ ⊢< l > t →βη* t2 : T →
  ∃ t3, Γ ⊢< l > t1 →βη* t3 : T ∧ Γ ⊢< l > t2 →βη* t3 : T.
Proof.
  set (R := λ t u, Γ ⊢< l > t ⇛β u : T).
  set (S := λ t u, Γ ⊢< l > t ⇛η u : T).
  assert (hc : confluent (union R S)).
  { apply hindley_rosen.
    - intros a b c [hab hb] [hac hc].
      destruct (pred_beta_diamond _ _ _ hb hc) as (d & hbd & hcd).
      exists d. split. all: split. 2,4: assumption.
      all: eapply pred_beta_conv. 2,4: eassumption.
      all: eapply validity_conv_right. all: eassumption.
    - intros a b c hb hc. eapply peta_diamond. all: eassumption.
    - intros a b c [hab hb] hc.
      destruct (commutation _ _ _ _ _ _ hb hc) as (d & hbd & hcd).
      exists d. split. 1: assumption.
      split. 2: assumption. eapply pred_beta_conv. 2: eassumption.
      eapply peta_typing_r. eassumption. }
  assert (e : ∀ a b, clos_refl_trans term (union R S) a b ↔ Γ ⊢< l > a →βη* b : T).
  { intros a b. split.
    - intros h. induction h as [a b [h | h] | | ].
      + apply pred_be_red_be. left. assumption.
      + apply pred_be_red_be. right. assumption.
      + apply rt_refl.
      + eapply rt_trans. all: eassumption.
    - intros h. induction h as [a b h | | ].
      + apply rt_step. destruct (red_be_pred_be _ _ _ _ _ h) as [h' | h'].
        * left. assumption.
        * right. assumption.
      + apply rt_refl.
      + eapply rt_trans. all: eassumption. }
  intros h1 h2. apply e in h1, h2.
  destruct (hc _ _ _ h1 h2) as (t3 & h13 & h23).
  exists t3. split. all: apply e. all: assumption.
Qed.

(** ** Church–Rosser and conversion (Corollary 9.7 and Lemma 9.8)

  Convertible terms have a common reduct, by induction on conversion, using
  congruence rules for the reflexive-transitive closure (Congruence.v) and confluence
  for transitivity. Lemma 9.8 follows. *)

Lemma rtc_be_ctx Γ Δ l T t u :
  Γ ⊢< l > t →βη* u : T →
  ⊢ Γ ≡ Δ →
  Δ ⊢< l > t →βη* u : T.
Proof.
  intros. be_rtc_cong rtc_ctx. all: eassumption.
Qed.

Lemma rtc_be_conv Γ l A B t u :
  Γ ⊢< l > t →βη* u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t →βη* u : B.
Proof.
  intros. be_rtc_cong rtc_conv. all: eassumption.
Qed.

Lemma rtc_be_ext Γ i A A' l t u T :
  Γ ,, (i , A) ⊢< l > t →βη* u : T →
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A') ⊢< l > t →βη* u : T.
Proof.
  intros. eapply rtc_be_ctx. 1: eassumption. apply ctx_conv_ext. assumption.
Qed.

Definition joinable Γ l T t u :=
  ∃ w, Γ ⊢< l > t →βη* w : T ∧ Γ ⊢< l > u →βη* w : T.

Lemma joinable_step Γ l T t u :
  Γ ⊢< l > t →βη u : T →
  joinable Γ l T t u.
Proof.
  intros h. exists u. split.
  - apply rt_step. assumption.
  - apply rt_refl.
Qed.

Lemma conv_joinable_gen :
  (∀ Γ l t A, Γ ⊢< l > t : A → True) ∧
  (∀ Γ l t u A, Γ ⊢< l > t ≡ u : A → joinable Γ l A t u).
Proof.
  apply typing_mutind. all: try solve [ intros ; exact I ].
  - (* Π *)
    intros Γ i j A B A' B' hA _ hAA' (wA & hA1 & hA2) hBB' (wB & hB1 & hB2).
    exists (Pi i j wA wB). split.
    + be_rtc_cong rtc_Pi. all: eauto using validity_conv_left.
    + be_rtc_cong rtc_Pi. 1: eauto using validity_conv_right.
      * eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
      * assumption.
      * eapply rtc_be_ext. all: eassumption.
  - (* λ *)
    intros Γ i j A B t A' B' t' hA _ hAA' (wA & hA1 & hA2) hBB' (wB & hB1 & hB2) htt' (wt & ht1 & ht2).
    exists (lam i j wA wB wt). split.
    + be_rtc_cong rtc_lam. all: eauto using validity_conv_left.
    + eapply rtc_be_conv. 2: (apply conv_sym ; apply conv_pi' ; eassumption).
      be_rtc_cong rtc_lam. 1: eauto using validity_conv_right.
      * eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
      * eapply ty_conv_ext. 2: eassumption. eapply type_conv. 2: eassumption.
        eauto using validity_conv_right.
      * assumption.
      * eapply rtc_be_ext. all: eassumption.
      * eapply rtc_be_ext. 2: eassumption. eapply rtc_be_conv. all: eassumption.
  - (* application *)
    intros Γ i j A B t u A' B' t' u' hA _ hAA' (wA & hA1 & hA2) hBB' (wB & hB1 & hB2)
      htt' (wt & ht1 & ht2) huu' (wu & hu1 & hu2).
    exists (app i j wA wB wt wu). split.
    + be_rtc_cong rtc_app. all: eauto using validity_conv_left.
    + eapply rtc_be_conv. 2: (apply conv_sym ; eapply conv_subst1 ; eassumption).
      be_rtc_cong rtc_app. 1: eauto using validity_conv_right.
      * eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
      * eapply type_conv. 1: eauto using validity_conv_right. apply conv_pi'. all: assumption.
      * eapply type_conv. 1: eauto using validity_conv_right. assumption.
      * assumption.
      * eapply rtc_be_ext. all: eassumption.
      * eapply rtc_be_conv. 1: eassumption. apply conv_pi'. all: assumption.
      * eapply rtc_be_conv. all: eassumption.
  - (* Σ *)
    intros Γ i j A B A' B' hA _ hAA' (wA & hA1 & hA2) hBB' (wB & hB1 & hB2).
    exists (Sigma i j wA wB). split.
    + be_rtc_cong rtc_Sigma. all: eauto using validity_conv_left.
    + be_rtc_cong rtc_Sigma. 1: eauto using validity_conv_right.
      * eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
      * assumption.
      * eapply rtc_be_ext. all: eassumption.
  - (* pair *)
    intros Γ i j A B a b A' B' a' b' hA _ hAA' (wA & hA1 & hA2) hBB' (wB & hB1 & hB2)
      haa' (wa & ha1 & ha2) hbb' (wb & hb1 & hb2).
    exists (pair i j wA wB wa wb). split.
    + be_rtc_cong rtc_pair. all: eauto using validity_conv_left.
    + eapply rtc_be_conv. 2: (apply conv_sym ; apply conv_sigma' ; eassumption).
      assert (hB' : Γ ⊢< lsucc j > B <[ a .. ] ≡ B' <[ a' .. ] : Sort j).
      { eapply conv_subst1. all: eassumption. }
      be_rtc_cong rtc_pair. 1: eauto using validity_conv_right.
      * eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
      * eapply type_conv. 1: eauto using validity_conv_right. assumption.
      * eapply type_conv. 1: eauto using validity_conv_right. assumption.
      * assumption.
      * eapply rtc_be_ext. all: eassumption.
      * eapply rtc_be_conv. all: eassumption.
      * eapply rtc_be_conv. all: eassumption.
  - (* first projection *)
    intros Γ i j A B t A' B' t' hA _ hAA' (wA & hA1 & hA2) hBB' (wB & hB1 & hB2) htt' (wt & ht1 & ht2).
    exists (pi1 i j wA wB wt). split.
    + be_rtc_cong rtc_pi1. all: eauto using validity_conv_left.
    + eapply rtc_be_conv. 2: (apply conv_sym ; eassumption).
      be_rtc_cong rtc_pi1. 1: eauto using validity_conv_right.
      * eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
      * eapply type_conv. 1: eauto using validity_conv_right. apply conv_sigma'. all: assumption.
      * assumption.
      * eapply rtc_be_ext. all: eassumption.
      * eapply rtc_be_conv. 1: eassumption. apply conv_sigma'. all: assumption.
  - (* second projection *)
    intros Γ i j A B t A' B' t' hA _ hAA' (wA & hA1 & hA2) hBB' (wB & hB1 & hB2) htt' (wt & ht1 & ht2).
    exists (pi2 i j wA wB wt). split.
    + be_rtc_cong rtc_pi2. all: eauto using validity_conv_left.
    + assert (hp : Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A' B' t' : A) by (econstructor ; eassumption).
      eapply rtc_be_conv. 2: (apply conv_sym ; eapply conv_subst1 ; eassumption).
      be_rtc_cong rtc_pi2. 1: eauto using validity_conv_right.
      * eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
      * eapply type_conv. 1: eauto using validity_conv_right. apply conv_sigma'. all: assumption.
      * assumption.
      * eapply rtc_be_ext. all: eassumption.
      * eapply rtc_be_conv. 1: eassumption. apply conv_sigma'. all: assumption.
  - (* successor *)
    intros Γ t t' htt' (wt & ht1 & ht2).
    exists (succ wt). split.
    all: be_rtc_cong rtc_succ. all: assumption.
  - (* recursor *)
    intros Γ l P t a b P' t' a' b' hP _ hPP' (wP & hP1 & hP2) htt' (wt & ht1 & ht2)
      haa' (wa & ha1 & ha2) hbb' (wb & hb1 & hb2).
    exists (rec l wP wt wa wb). split.
    + be_rtc_cong rtc_rec. all: eauto using validity_conv_left.
    + assert (hz : Γ ⊢< lsucc l > P <[ zero .. ] ≡ P' <[ zero .. ] : Sort l).
      { eapply conv_subst1. 1: eassumption. apply conv_refl. constructor.
        eauto using validity_conv_ctx. }
      assert (hs : Γ ,, (lzero , Nat) ,, (l, P) ⊢< lsucc l > P <[ psucc ] ≡ P' <[ psucc ] : Sort l).
      { apply conv_psucc. assumption. }
      eapply rtc_be_conv. 2: (apply conv_sym ; eapply conv_subst1 ; eassumption).
      be_rtc_cong rtc_rec. 1: eauto using validity_conv_right.
      * eauto using validity_conv_right.
      * eapply type_conv. 1: eauto using validity_conv_right. assumption.
      * eapply ty_conv_ext. 2: eassumption. eapply type_conv. 2: eassumption.
        eauto using validity_conv_right.
      * assumption.
      * assumption.
      * eapply rtc_be_conv. all: eassumption.
      * eapply rtc_be_ext. 2: eassumption. eapply rtc_be_conv. all: eassumption.
  - (* functional β *)
    intros. apply joinable_step. left. split. 2: constructor.
    econstructor. 1,2,4: assumption. constructor. all: assumption.
  - (* first projection β *)
    intros. apply joinable_step. left. split. 2: constructor.
    econstructor. 1,2: assumption. constructor. all: assumption.
  - (* second projection β *)
    intros. apply joinable_step. left. split. 2: constructor.
    eapply type_conv.
    + econstructor. 1,2: eassumption. constructor. all: eassumption.
    + eapply conv_sort_refl_subst1. 1: eassumption. eapply conv_pi1pair. all: eassumption.
  - (* first recursor β *)
    intros. apply joinable_step. left. split. 2: constructor.
    econstructor. all: eauto using typing, validity_ty_ctx.
  - (* second recursor β *)
    intros. apply joinable_step. left. split. 2: constructor.
    econstructor. all: eauto using typing.
  - (* η for Π *)
    intros Γ i j A B t hA _ hB _ ht _. apply joinable_step. right.
    eapply (eta_expand _ _ _ _ (Pi i j A B)). 1: assumption.
    split. 1: constructor. apply conv_refl. constructor. all: assumption.
  - (* η for Σ *)
    intros Γ i j A B t hA _ hB _ ht _. apply joinable_step. right.
    eapply (eta_expand _ _ _ _ (Sigma i j A B)). 1: assumption.
    split. 1: constructor. apply conv_refl. constructor. all: assumption.
  - (* η for the unit type *)
    intros Γ l t ht _. apply joinable_step. right.
    eapply (eta_expand _ _ _ _ (Unit l)). 1: assumption.
    split. 1: constructor. apply conv_refl. constructor. eauto using validity_ty_ctx.
  - (* reflexivity *)
    intros. exists t. split. all: apply rt_refl.
  - (* symmetry *)
    intros Γ l t u A _ (w & h1 & h2). exists w. split. all: assumption.
  - (* transitivity *)
    intros Γ l t u v A _ (w1 & h1 & h2) _ (w2 & h3 & h4).
    destruct (confluence _ _ _ _ _ _ h2 h3) as (w & h5 & h6).
    exists w. split. all: eapply rt_trans ; eassumption.
  - (* conversion *)
    intros Γ l A B t t' _ (w & h1 & h2) hAB.
    exists w. split. all: eapply rtc_be_conv ; eassumption.
Qed.

(** Corollary 9.7 *)
Corollary church_rosser Γ l t u T :
  Γ ⊢< l > t ≡ u : T →
  ∃ w, Γ ⊢< l > t →βη* w : T ∧ Γ ⊢< l > u →βη* w : T.
Proof.
  apply conv_joinable_gen.
Qed.

Lemma rtc_be_sound Γ l T t u :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t →βη* u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros. be_rtc_cong rtc_sound. all: eassumption.
Qed.

Lemma rtc_be_typing Γ l T t u :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t →βη* u : T →
  Γ ⊢< l > u : T.
Proof.
  intros. eapply validity_conv_right. eapply rtc_be_sound. all: eassumption.
Qed.

(** Lemma 9.8 *)
Lemma conv_convr Γ l t u T :
  Γ ⊢< l > t ≡ u : T ↔ Γ ⊢< l > t : T ∧ convr Γ l T t u.
Proof.
  split.
  - intros h. split. 1: eauto using validity_conv_left.
    destruct (church_rosser _ _ _ _ _ h) as (w & h1 & h2).
    eapply rst_trans.
    + apply clos_rt_clos_rst. exact h1.
    + apply rst_sym. apply clos_rt_clos_rst. exact h2.
  - intros [ht h].
    enough (gen : ∀ x y, convr Γ l T x y → Γ ⊢< l > x : T ∨ Γ ⊢< l > y : T → Γ ⊢< l > x ≡ y : T).
    { apply gen. 1: assumption. left. assumption. }
    clear ht h. intros x y h. induction h as [x y h | x | x y h ih | x y z h1 ih1 h2 ih2].
    + intros _. apply red_be_sound. assumption.
    + intros [hx | hx]. all: apply conv_refl. all: assumption.
    + intros hxy. apply conv_sym. apply ih. destruct hxy. all: auto.
    + intros [hx | hz].
      * assert (hxy : Γ ⊢< l > x ≡ y : T) by auto.
        eapply conv_trans. 1: eassumption.
        apply ih2. left. eapply validity_conv_right. eassumption.
      * assert (hyz : Γ ⊢< l > y ≡ z : T) by auto.
        eapply conv_trans. 2: eassumption.
        apply ih1. right. eapply validity_conv_left. eassumption.
Qed.

End Confluence.

End Make.
