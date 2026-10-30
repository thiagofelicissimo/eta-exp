(** * Parallel η-expansion (Section 5) *)

From Stdlib Require Import Utf8 List Arith Lia Setoid Morphisms Relation_Definitions
  Relation_Operators Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require BetaEta.

Module Make (Import L : Levels).

Include BetaEta.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

Reserved Notation "Γ ⊢< l > t ⇛η u : T" (at level 50, l, t, u, T at next level).

(** ** Definition 5.1

  The congruence rules reduce all the immediate subterms of the source, at its
  premises; the expansion and conversion rules come last, so that [econstructor]
  tries the congruence rules first. *)
Inductive peta : ctx → level → term → term → term → Prop :=

| peta_var Γ x l A :
    ⊢ Γ →
    Γ ∋< l > x : A →
    Γ ⊢< l > var x ⇛η var x : A

| peta_sort Γ l :
    ⊢ Γ →
    Γ ⊢< lsucc (lsucc l) > Sort l ⇛η Sort l : Sort (lsucc l)

| peta_pi Γ i j A B A' B' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lsucc (lmax i j) > Pi i j A B ⇛η Pi i j A' B' : Sort (lmax i j)

| peta_lam Γ i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ,, (i , A) ⊢< j > t ⇛η t' : B →
    Γ ⊢< lmax i j > lam i j A B t ⇛η lam i j A' B' t' : Pi i j A B

| peta_app Γ i j A B t u A' B' t' u' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Pi i j A B →
    Γ ⊢< i > u ⇛η u' : A →
    Γ ⊢< j > app i j A B t u ⇛η app i j A' B' t' u' : B <[ u .. ]

| peta_sigma Γ i j A B A' B' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lsucc (lmax i j) > Sigma i j A B ⇛η Sigma i j A' B' : Sort (lmax i j)

| peta_pair Γ i j A B a b A' B' a' b' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< i > a ⇛η a' : A →
    Γ ⊢< j > b ⇛η b' : B <[ a .. ] →
    Γ ⊢< lmax i j > pair i j A B a b ⇛η pair i j A' B' a' b' : Sigma i j A B

| peta_pi1 Γ i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B →
    Γ ⊢< i > pi1 i j A B t ⇛η pi1 i j A' B' t' : A

| peta_pi2 Γ i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B →
    Γ ⊢< j > pi2 i j A B t ⇛η pi2 i j A' B' t' : B <[ (pi1 i j A B t) .. ]

| peta_unit Γ l :
    ⊢ Γ →
    Γ ⊢< lsucc l > Unit l ⇛η Unit l : Sort l

| peta_star Γ l :
    ⊢ Γ →
    Γ ⊢< l > star l ⇛η star l : Unit l

| peta_nat Γ :
    ⊢ Γ →
    Γ ⊢< lsucc lzero > Nat ⇛η Nat : Sort lzero

| peta_zero Γ :
    ⊢ Γ →
    Γ ⊢< lzero > zero ⇛η zero : Nat

| peta_succ Γ t t' :
    Γ ⊢< lzero > t ⇛η t' : Nat →
    Γ ⊢< lzero > succ t ⇛η succ t' : Nat

| peta_rec Γ l P t a b P' t' a' b' :
    Γ ,, (lzero , Nat) ⊢< lsucc l > P ⇛η P' : Sort l →
    Γ ⊢< lzero > t ⇛η t' : Nat →
    Γ ⊢< l > a ⇛η a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b ⇛η b' : P <[ psucc ] →
    Γ ⊢< l > rec l P t a b ⇛η rec l P' t' a' b' : P <[ t .. ]

| peta_expand Γ l t t' T h :
    Γ ⊢< l > t ⇛η t' : T →
    Γ ⊢ T ▹ h →
    Γ ⊢< l > t ⇛η eta_exp h t' : T

| peta_conv Γ l t t' A B :
    Γ ⊢< l > t ⇛η t' : A →
    Γ ⊢< lsucc l > A ≡ B : Sort l →
    Γ ⊢< l > t ⇛η t' : B

where "Γ ⊢< l > t ⇛η u : T" := (peta Γ l t u T).

(** ** Lemma 5.2 *)

(** Lemma 5.2(1) *)
Lemma peta_refl Γ l t T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ⇛η t : T.
Proof.
  induction 1.
  all: eauto using peta.
Qed.

(** Lemma 5.2(2) *)
Lemma peta_conv_sound Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  induction 1.
  all: try solve [ econstructor ; eauto using validity_conv_left, typing ].
  all: try solve [ apply conv_refl ; eauto using typing ].
  eapply conv_trans. 1: eassumption.
  eapply eta_typing. 2: eassumption.
  eapply validity_conv_right. eassumption.
Qed.

Lemma peta_typing_l Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  Γ ⊢< l > t : T.
Proof.
  intros h. eapply validity_conv_left. apply peta_conv_sound. eassumption.
Qed.

Lemma peta_typing_r Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  Γ ⊢< l > u : T.
Proof.
  intros h. eapply validity_conv_right. apply peta_conv_sound. eassumption.
Qed.

Lemma peta_ctx Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  ⊢ Γ.
Proof.
  intros h. eapply validity_ty_ctx. eapply peta_typing_l. eassumption.
Qed.

Lemma meta_conv_peta Γ l t u A B :
  Γ ⊢< l > t ⇛η u : A →
  A = B →
  Γ ⊢< l > t ⇛η u : B.
Proof.
  intros ? ->. assumption.
Qed.

Lemma meta_rhs_peta Γ l t u u' A :
  Γ ⊢< l > t ⇛η u : A →
  u = u' →
  Γ ⊢< l > t ⇛η u' : A.
Proof.
  intros ? ->. assumption.
Qed.

Ltac peta_typing :=
  repeat match goal with
  | h : ?G ⊢< ?l > ?t ⇛η ?u : ?T |- _ =>
    lazymatch goal with
    | _ : G ⊢< l > t : T |- _ => fail
    | _ => pose proof (peta_typing_l _ _ _ _ _ h)
    end
  end.

(** ** Weakening, substitution and context conversion *)

Lemma neg_form_ren Γ Δ ρ T h :
  Γ ⊢ T ▹ h →
  ⊢ Δ →
  Δ ⊢r ρ : Γ →
  Δ ⊢ ρ ⋅ T ▹ ρ ⋅ h.
Proof.
  intros [hh hT] hΔ hρ. split.
  - destruct hh. all: constructor.
  - replace (nlvl (ρ ⋅ h)) with (nlvl h) by (destruct hh ; reflexivity).
    eapply conv_ren in hT. 2,3: eassumption. 2: reflexivity. exact hT.
Qed.

Lemma eta_exp_ren h t ρ :
  is_neg_canonical h →
  ρ ⋅ (eta_exp h t) = eta_exp (ρ ⋅ h) (ρ ⋅ t).
Proof.
  intros []. all: cbn. 3: reflexivity.
  - f_equal. f_equal. all: rasimpl. all: reflexivity.
  - reflexivity.
Qed.

Ltac peta_ren_side :=
  solve [ eauto using conv_ren, type_ren with sidecond
        | eapply meta_conv_peta ; [ eauto using conv_ren, type_ren with sidecond | eqtac ] ].

(** Lemma 5.2(3), weakening, as stability under well-typed renamings. *)
Lemma peta_ren Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  ∀ Δ ρ,
    ⊢ Δ →
    Δ ⊢r ρ : Γ →
    Δ ⊢< l > ρ ⋅ t ⇛η ρ ⋅ u : ρ ⋅ T.
Proof.
  induction 1 ; intros Δ ρ hΔ hρ ; peta_typing ; cbn.
  all: try solve [ econstructor ; eauto using varty_ren ].
  all: try solve [ eapply meta_conv_peta ; [ econstructor ; peta_ren_side | eqtac ] ].
  - rec_ctx peta_ren_side.
    eapply meta_conv_peta. 1: econstructor. 5: eqtac.
    all: peta_ren_side.
  - rewrite eta_exp_ren. 2: apply H0.
    econstructor. 1: eauto.
    eapply neg_form_ren. all: eassumption.
Qed.

Lemma peta_weak Γ l t u T i A :
  Γ ⊢< l > t ⇛η u : T →
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< l > S ⋅ t ⇛η S ⋅ u : S ⋅ T.
Proof.
  intros h hA. eapply peta_ren. 1: eassumption.
  - econstructor. all: eauto using validity_ty_ctx.
  - apply WellRen_S.
Qed.

(** ** Substitution (Lemma 5.6) *)

(** Parallel η-expansion, extended pointwise to substitutions. *)
Reserved Notation "Γ ⊢s σ ⇛η τ : Δ" (at level 50, σ, τ, Δ at next level).

Inductive PSubst (Γ : ctx) : ctx → (nat → term) → (nat → term) → Prop :=
| ps_sempty (σ τ : nat → term) : Γ ⊢s σ ⇛η τ : ∙
| ps_scons (σ τ : nat → term) (Δ : ctx) l A :
  Γ ⊢s (↑ >> σ) ⇛η (↑ >> τ) : Δ →
  Γ ⊢< l > σ var_zero ⇛η τ var_zero : A <[ ↑ >> σ ] →
  Γ ⊢s σ ⇛η τ : Δ ,, (l , A)
where "Γ ⊢s σ ⇛η τ : Δ" := (PSubst Γ Δ σ τ).

#[export] Instance PSubst_morphism :
  Proper (eq ==> eq ==> (`=1`) ==> (`=1`) ==> iff) PSubst.
Proof.
  intros Γ ? <- Δ ? <- σ σ' e θ θ' e'.
  revert σ σ' e θ θ' e'. wlog_iff. intros σ σ' e θ θ' e' h.
  induction h as [| σ θ Δ l A h ih ho] in σ', e, θ', e' |- *.
  - constructor.
  - constructor.
    + eapply ih ; unfold ">>". all: intro ; eauto.
    + rewrite <- e, <- e'.
      erewrite ext_term. 1: eassumption.
      intros x. unfold ">>". cbn. rewrite e. reflexivity.
Qed.

Lemma autosubst_simpl_PSubst :
  ∀ Γ Δ s1 s2 s3 s4,
    SubstSimplification s1 s2 →
    SubstSimplification s3 s4 →
    Γ ⊢s s1 ⇛η s3 : Δ ↔ Γ ⊢s s2 ⇛η s4 : Δ.
Proof.
  intros ?????? h1 h2.
  apply PSubst_morphism. 1,2: eauto.
  - apply h1.
  - apply h2.
Qed.

#[export] Hint Rewrite -> autosubst_simpl_PSubst : rasimpl_outermost.

Lemma ps_scons_alt Γ Δ σ θ u v l A :
  Γ ⊢s σ ⇛η θ : Δ →
  Γ ⊢< l > u ⇛η v : A <[ σ ] →
  Γ ⊢s (u .: σ) ⇛η (v .: θ) : Δ ,, (l, A).
Proof.
  intros hs hu.
  constructor.
  - erewrite autosubst_simpl_PSubst. 2,3: exact _.
    assumption.
  - cbn. rasimpl. assumption.
Qed.

Lemma PSubst_weak Γ Δ σ θ l A :
  Γ ⊢s σ ⇛η θ : Δ →
  Γ ⊢< lsucc l > A : Sort l →
  Γ ,, (l, A) ⊢s (σ >> ren_term S) ⇛η (θ >> ren_term S) : Δ.
Proof.
  induction 1 as [| σ θ Δ i B h ih ho] in l, A |- *.
  - constructor.
  - constructor.
    + auto.
    + eapply meta_conv_peta.
      * unfold ">>". eapply peta_ren. 1: eassumption.
        1: econstructor ; eauto using validity_ty_ctx.
        eapply WellRen_S.
      * rasimpl. reflexivity.
Qed.

Lemma PSubst_up Γ Δ σ σ' l A :
  Γ ⊢s σ ⇛η σ' : Δ →
  Γ ⊢< lsucc l > A <[ σ ] : Sort l →
  Γ ,, (l, A <[ σ ]) ⊢s up_term σ ⇛η up_term σ' : Δ ,, (l, A).
Proof.
  intros h h'.
  apply ps_scons_alt.
  - apply PSubst_weak ; assumption.
  - constructor. 1: econstructor ; eauto using validity_ty_ctx.
    eapply varty_meta.
    + constructor.
    + rasimpl. reflexivity.
Qed.

Lemma PSubst_conv Γ Δ σ θ :
  Γ ⊢s σ ⇛η θ : Δ →
  Γ ⊢s σ ≡ θ : Δ.
Proof.
  induction 1. all: constructor. all: eauto using peta_conv_sound.
Qed.

Lemma PSubst_typing Γ Δ σ θ :
  Γ ⊢s σ ⇛η θ : Δ →
  Γ ⊢s σ : Δ.
Proof.
  induction 1. all: constructor. all: eauto using peta_typing_l.
Qed.

Lemma varty_ps_subst Γ Δ σ θ x l A :
  Γ ∋< l > x : A →
  Δ ⊢s σ ⇛η θ : Γ →
  Δ ⊢< l > σ x ⇛η θ x : A <[ σ ].
Proof.
  intros hx hs.
  induction hs as [| σ θ Γ i B h ih ho] in x, l, A, hx |- *.
  1: inversion hx.
  inversion hx. all: subst.
  - rasimpl. assumption.
  - rasimpl. apply ih. assumption.
Qed.

Lemma PSubst_up_nat Γ Δ σ σ' :
  ⊢ Γ →
  Γ ⊢s σ ⇛η σ' : Δ →
  Γ ,, (lzero , Nat) ⊢s up_term σ ⇛η up_term σ' : Δ ,, (lzero , Nat).
Proof.
  intros. change Nat with (Nat <[ σ ]) at 1.
  eapply PSubst_up. 1: eassumption.
  cbn. eauto using typing.
Qed.

#[export] Hint Resolve PSubst_up PSubst_up_nat : binders.

Ltac peta_subst_ih :=
  match goal with
  | IH : ∀ Δ σ τ, ⊢ Δ → Δ ⊢s σ ⇛η τ : _ → _ |- _ ⊢< _ > _ ⇛η _ : _ =>
    eapply meta_conv_peta ; [ eapply IH ; eauto with binders | eqtac ]
  end.

(** Lemma 5.6 *)
Lemma peta_subst Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  ∀ Δ σ τ,
    ⊢ Δ →
    Δ ⊢s σ ⇛η τ : Γ →
    Δ ⊢< l > t <[ σ ] ⇛η u <[ τ ] : T <[ σ ].
Proof.
  induction 1 ; intros Δ σ τ hΔ hσ ; peta_typing ; cbn.
  all: pose proof (PSubst_conv _ _ _ _ hσ).
  all: pose proof (PSubst_typing _ _ _ _ hσ).
  all: try solve [ eauto using varty_ps_subst ].
  all: try solve [ econstructor ; eauto ].
  all: try solve [ eapply meta_conv_peta ; [ econstructor ; peta_subst_ih | eqtac ] ].
  - assert (⊢ Δ ,, (lzero , Nat)) by eauto using ctx_cons, typing.
    assert (Δ ,, (lzero , Nat) ⊢< lsucc l > P <[ up_term σ ] : Sort l) by eauto with binders.
    assert (⊢ Δ ,, (lzero , Nat) ,, (l, P <[ up_term σ ])) by eauto using ctx_cons.
    eapply meta_conv_peta. 1: econstructor. 5: eqtac.
    all: peta_subst_ih.
  - destruct H0 as [hh hT].
    rewrite eta_exp_subst. 2: assumption.
    econstructor. 1: eauto.
    split. 1: apply is_neg_canonical_subst ; assumption.
    rewrite nlvl_subst. 2: assumption.
    eapply subst_conv. all: eauto.
  - econstructor. 1: eauto.
    eapply subst_conv_sort. all: eassumption.
Qed.

(** Lemma 5.2(3), context conversion. *)

Lemma PSubst_id_conv Γ Δ :
  ⊢ Γ ≡ Δ →
  Δ ⊢s var ⇛η var : Γ.
Proof.
  induction 1 as [| Γ A Δ B l hc ih hAB].
  - constructor.
  - assert (hΔ : ⊢ Δ) by eauto using validity_ctx_conv_right.
    assert (hBA : Δ ⊢< lsucc l > B ≡ A : Sort l).
    { eapply conv_in_ctx_conv. 1: eassumption. apply conv_sym. assumption. }
    assert (hB : Δ ⊢< lsucc l > B : Sort l) by eauto using validity_conv_left.
    assert (hΔB : ⊢ Δ ,, (l , B)) by eauto using ctx_cons.
    constructor.
    + change (↑ >> var) with (var >> ren_term S).
      apply PSubst_weak. all: assumption.
    + eapply peta_conv.
      * constructor. 1: assumption. constructor.
      * rasimpl. eapply conv_ren.
        -- exact hBA.
        -- assumption.
        -- apply WellRen_S.
        -- reflexivity.
Qed.

Lemma peta_conv_ctx Γ Δ l t u T :
  ⊢ Γ ≡ Δ →
  Γ ⊢< l > t ⇛η u : T →
  Δ ⊢< l > t ⇛η u : T.
Proof.
  intros hc h.
  eapply peta_subst with (σ := var) (τ := var) in h.
  - rasimpl in h. exact h.
  - eauto using validity_ctx_conv_right.
  - apply PSubst_id_conv. assumption.
Qed.

Lemma peta_conv_ext Γ i A A' l t u T :
  Γ ,, (i , A) ⊢< l > t ⇛η u : T →
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A') ⊢< l > t ⇛η u : T.
Proof.
  intros h hA. eapply peta_conv_ctx. 2: eassumption.
  apply ctx_conv_ext. assumption.
Qed.

Lemma peta_conv_ty Γ l t u A B :
  Γ ⊢< l > t ⇛η u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t ⇛η u : B.
Proof.
  intros. eapply peta_conv. all: eassumption.
Qed.

Lemma peta_conv_ty_sym Γ l t u A B :
  Γ ⊢< l > t ⇛η u : A →
  Γ ⊢< lsucc l > B ≡ A : Sort l →
  Γ ⊢< l > t ⇛η u : B.
Proof.
  intros. eapply peta_conv. 1: eassumption. apply conv_sym. assumption.
Qed.

(** Lemma 5.2(4) *)
Lemma red_eta_peta Γ l t u T :
  Γ ⊢< l > t →η u : T →
  Γ ⊢< l > t ⇛η u : T.
Proof.
  induction 1.
  1: eapply peta_expand ; [ apply peta_refl | ] ; eassumption.
  27: eapply peta_conv ; eassumption.
  all: econstructor ; eauto using peta_refl.
Qed.

(** The reflexive-transitive closure of [→η], at fixed context, level and type. *)
Notation "Γ ⊢< l > t →η* u : T" := (rtc red_eta Γ l T t u)
  (at level 50, l, t, u, T at next level).

(** The congruence lemmas of [Congruence.v], for [→η]. *)
Ltac eta_rtc_cong lem :=
  eapply lem ;
  [ apply red_eta_conv | intros ; eapply eta_conv ; eassumption
  | intros ; eapply red_eta_conv_ctx ; eassumption
  | .. ] ;
  try (intros ; solve [ econstructor ; eassumption ]).

(** Lemma 5.2(5) *)
Lemma peta_red_eta Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  Γ ⊢< l > t →η* u : T.
Proof.
  induction 1 ; peta_typing.
  all: try solve [ apply rt_refl ].
  - eta_rtc_cong rtc_Pi. all: assumption.
  - eta_rtc_cong rtc_lam. all: assumption.
  - eta_rtc_cong rtc_app. all: assumption.
  - eta_rtc_cong rtc_Sigma. all: assumption.
  - eta_rtc_cong rtc_pair. all: assumption.
  - eta_rtc_cong rtc_pi1. all: assumption.
  - eta_rtc_cong rtc_pi2. all: assumption.
  - eta_rtc_cong rtc_succ. assumption.
  - eta_rtc_cong rtc_rec. all: assumption.
  - eapply rt_trans. 1: eassumption.
    apply rt_step. constructor. 2: assumption.
    eapply peta_typing_r. eassumption.
  - eta_rtc_cong rtc_conv. all: eassumption.
Qed.

(** ** Stacking expansions (Lemma 5.3) *)

(** Lemma 5.3(1) *)
Lemma peta_stack_r Γ l t t' T H :
  Γ ⊢< l > t ⇛η t' : T →
  neg_forms Γ T H →
  Γ ⊢< l > t ⇛η etas H t' : T.
Proof.
  intros h hH. induction hH. 1: assumption.
  cbn. eapply peta_expand. all: assumption.
Qed.

Lemma peta_eta Γ l t t' T h :
  Γ ⊢< l > t ⇛η t' : T →
  Γ ⊢ T ▹ h →
  Γ ⊢< l > eta_exp h t ⇛η eta_exp h t' : T.
Proof.
  intros htt hTh.
  pose proof (neg_form_inv _ _ _ hTh) as hcomp.
  destruct (eta_typing _ _ _ _ _ (peta_typing_l _ _ _ _ _ htt) hTh) as (-> & _ & _).
  destruct hTh as [hh hT].
  eapply peta_conv_ty_sym. 2: eassumption.
  eapply peta_conv_ty in htt. 2: eassumption.
  destruct hh as [i j A B | i j A B | k].
  - cbn in *. destruct hcomp as [hAty hBty].
    assert (hΓA : ⊢ Γ ,, (i , A)) by eauto using ctx_cons, validity_ty_ctx.
    econstructor. 1,2: apply peta_refl ; assumption.
    eapply meta_conv_peta. 1: econstructor.
    + apply peta_refl. exact (ty_weak _ _ _ (Sort i) _ _ hAty hAty).
    + apply peta_refl. eapply type_ren. 1: eassumption.
      * econstructor. 1: assumption. exact (ty_weak _ _ _ (Sort i) _ _ hAty hAty).
      * eapply WellRen_up. 2: reflexivity. apply WellRen_S.
      * reflexivity.
    + eapply peta_weak in htt. 2: exact hAty. exact htt.
    + constructor. 1: eauto using ctx_cons, ty_weak.
      constructor.
    + rasimpl. apply subst_var0_shift.
  - cbn in *. destruct hcomp as [hAty hBty].
    econstructor. 1,2: apply peta_refl ; assumption.
    + econstructor. 1,2: apply peta_refl ; assumption. assumption.
    + econstructor. 1,2: apply peta_refl ; assumption. assumption.
  - apply peta_refl. constructor. eauto using peta_ctx.
Qed.

(** Lemma 5.3(2) *)
Lemma peta_stack Γ l t t' T H :
  Γ ⊢< l > t ⇛η t' : T →
  neg_forms Γ T H →
  Γ ⊢< l > etas H t ⇛η etas H t' : T.
Proof.
  intros h hH. induction hH. 1: assumption.
  cbn. apply peta_eta. all: assumption.
Qed.

(** ** Inversion (Lemma 5.4)

  [pcong Γ l t c T] states that [Γ ⊢< l > t ⇛η c : T] is derivable by a congruence
  rule followed by conversion rules: [c] has the same constructor and levels as [t],
  its immediate subterms are reducts of the ones of [t] at the premises of [t], and
  [T] is convertible to the canonical type of [t]. *)

Inductive pcong (Γ : ctx) (l : level) : term → term → term → Prop :=
| pc_var x A T :
    ⊢ Γ →
    Γ ∋< l > x : A →
    Γ ⊢< lsucc l > T ≡ A : Sort l →
    pcong Γ l (var x) (var x) T
| pc_sort k T :
    ⊢ Γ →
    l = lsucc (lsucc k) →
    Γ ⊢< lsucc (lsucc (lsucc k)) > T ≡ Sort (lsucc k) : Sort (lsucc (lsucc k)) →
    pcong Γ l (Sort k) (Sort k) T
| pc_pi i j A B A' B' T :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    l = lsucc (lmax i j) →
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)) →
    pcong Γ l (Pi i j A B) (Pi i j A' B') T
| pc_lam i j A B t A' B' t' T :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ,, (i , A) ⊢< j > t ⇛η t' : B →
    l = lmax i j →
    Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j) →
    pcong Γ l (lam i j A B t) (lam i j A' B' t') T
| pc_app i j A B t u A' B' t' u' T :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Pi i j A B →
    Γ ⊢< i > u ⇛η u' : A →
    l = j →
    Γ ⊢< lsucc j > T ≡ B <[ u .. ] : Sort j →
    pcong Γ l (app i j A B t u) (app i j A' B' t' u') T
| pc_sigma i j A B A' B' T :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    l = lsucc (lmax i j) →
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)) →
    pcong Γ l (Sigma i j A B) (Sigma i j A' B') T
| pc_pair i j A B a b A' B' a' b' T :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< i > a ⇛η a' : A →
    Γ ⊢< j > b ⇛η b' : B <[ a .. ] →
    l = lmax i j →
    Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j) →
    pcong Γ l (pair i j A B a b) (pair i j A' B' a' b') T
| pc_pi1 i j A B t A' B' t' T :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B →
    l = i →
    Γ ⊢< lsucc i > T ≡ A : Sort i →
    pcong Γ l (pi1 i j A B t) (pi1 i j A' B' t') T
| pc_pi2 i j A B t A' B' t' T :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B →
    l = j →
    Γ ⊢< lsucc j > T ≡ B <[ (pi1 i j A B t) .. ] : Sort j →
    pcong Γ l (pi2 i j A B t) (pi2 i j A' B' t') T
| pc_unit k T :
    ⊢ Γ →
    l = lsucc k →
    Γ ⊢< lsucc (lsucc k) > T ≡ Sort k : Sort (lsucc k) →
    pcong Γ l (Unit k) (Unit k) T
| pc_star k T :
    ⊢ Γ →
    l = k →
    Γ ⊢< lsucc k > T ≡ Unit k : Sort k →
    pcong Γ l (star k) (star k) T
| pc_nat T :
    ⊢ Γ →
    l = lsucc lzero →
    Γ ⊢< lsucc (lsucc lzero) > T ≡ Sort lzero : Sort (lsucc lzero) →
    pcong Γ l Nat Nat T
| pc_zero T :
    ⊢ Γ →
    l = lzero →
    Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero →
    pcong Γ l zero zero T
| pc_succ t t' T :
    Γ ⊢< lzero > t ⇛η t' : Nat →
    l = lzero →
    Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero →
    pcong Γ l (succ t) (succ t') T
| pc_rec k P t a b P' t' a' b' T :
    Γ ,, (lzero , Nat) ⊢< lsucc k > P ⇛η P' : Sort k →
    Γ ⊢< lzero > t ⇛η t' : Nat →
    Γ ⊢< k > a ⇛η a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (k , P) ⊢< k > b ⇛η b' : P <[ psucc ] →
    l = k →
    Γ ⊢< lsucc k > T ≡ P <[ t .. ] : Sort k →
    pcong Γ l (rec k P t a b) (rec k P' t' a' b') T.

Lemma pcong_peta Γ l t c T :
  pcong Γ l t c T →
  Γ ⊢< l > t ⇛η c : T.
Proof.
  intros h. destruct h. all: subst.
  all: eapply peta_conv_ty_sym ; [ econstructor ; eassumption | assumption ].
Qed.

Lemma pcong_conv Γ l t c A B :
  pcong Γ l t c A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  pcong Γ l t c B.
Proof.
  intros h hAB. destruct h. all: subst.
  all: econstructor ; eauto using conv_trans, conv_sym.
Qed.

(** Lemma 5.4 *)
Lemma peta_inv Γ l t v T :
  Γ ⊢< l > t ⇛η v : T →
  ∃ H c, v = etas H c ∧ neg_forms Γ T H ∧ pcong Γ l t c T.
Proof.
  intros h.
  assert (hT : Γ ⊢< lsucc l > T : Sort l).
  { eapply validity_ty_ty. eapply peta_typing_l. eassumption. }
  induction h.
  16:{ destruct IHh as (Hs & c & -> & hH & hc). 1: assumption.
       exists (h :: Hs), c. split. 1: reflexivity. split. 2: assumption.
       constructor. all: assumption. }
  16:{ destruct IHh as (Hs & c & -> & hH & hc). 1: eauto using validity_conv_left.
       exists Hs, c. split. 1: reflexivity. split.
       - eapply neg_forms_conv. all: eassumption.
       - eapply pcong_conv. all: eassumption. }
  all: eexists [], _ ; split ; [ reflexivity | split ; [ constructor | ] ].
  all: econstructor ; eauto using conv_refl.
Qed.

(** ** Congruence rules at convertible terms

  The congruence rules of [⇛η] can be applied to a term whose immediate subterms are
  convertible to the ones of a term [t], with reductions at the premises of [t]: as
  explained after Definition 2.6, the premises of the former are the ones of [t] up to
  conversion. *)

Lemma peta_pi_at Γ i j A A1 A3 B1 B3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ⊢< lsucc i > A1 ⇛η A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ⇛η B3 : Sort j →
  Γ ⊢< lsucc (lmax i j) > Pi i j A1 B1 ⇛η Pi i j A3 B3 : Sort (lmax i j).
Proof.
  intros hA hA1 hB1. constructor. 1: assumption.
  eapply peta_conv_ext. all: eassumption.
Qed.

Lemma peta_sigma_at Γ i j A A1 A3 B1 B3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ⊢< lsucc i > A1 ⇛η A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ⇛η B3 : Sort j →
  Γ ⊢< lsucc (lmax i j) > Sigma i j A1 B1 ⇛η Sigma i j A3 B3 : Sort (lmax i j).
Proof.
  intros hA hA1 hB1. constructor. 1: assumption.
  eapply peta_conv_ext. all: eassumption.
Qed.

Lemma peta_lam_at Γ i j A B A1 B1 t1 A3 B3 t3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lsucc i > A1 ⇛η A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ⇛η B3 : Sort j →
  Γ ,, (i , A) ⊢< j > t1 ⇛η t3 : B →
  Γ ⊢< lmax i j > lam i j A1 B1 t1 ⇛η lam i j A3 B3 t3 : Pi i j A B.
Proof.
  intros hA hB hA1 hB1 ht1.
  eapply peta_conv_ty_sym. 2: (apply conv_pi' ; eassumption).
  constructor. 1: assumption.
  - eapply peta_conv_ext. all: eassumption.
  - eapply peta_conv_ext. 2: eassumption.
    eapply peta_conv_ty. all: eassumption.
Qed.

Lemma peta_app_at Γ i j A B u A1 B1 t1 u1 A3 B3 t3 u3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< i > u ≡ u1 : A →
  Γ ⊢< lsucc i > A1 ⇛η A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ⇛η B3 : Sort j →
  Γ ⊢< lmax i j > t1 ⇛η t3 : Pi i j A B →
  Γ ⊢< i > u1 ⇛η u3 : A →
  Γ ⊢< j > app i j A1 B1 t1 u1 ⇛η app i j A3 B3 t3 u3 : B <[ u .. ].
Proof.
  intros hA hB hu hA1 hB1 ht1 hu1.
  eapply peta_conv_ty_sym. 2: (eapply conv_subst1 ; eassumption).
  constructor.
  - assumption.
  - eapply peta_conv_ext. all: eassumption.
  - eapply peta_conv_ty. 1: eassumption. apply conv_pi'. all: assumption.
  - eapply peta_conv_ty. all: eassumption.
Qed.

Lemma peta_pair_at Γ i j A B a A1 B1 a1 b1 A3 B3 a3 b3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< i > a ≡ a1 : A →
  Γ ⊢< lsucc i > A1 ⇛η A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ⇛η B3 : Sort j →
  Γ ⊢< i > a1 ⇛η a3 : A →
  Γ ⊢< j > b1 ⇛η b3 : B <[ a .. ] →
  Γ ⊢< lmax i j > pair i j A1 B1 a1 b1 ⇛η pair i j A3 B3 a3 b3 : Sigma i j A B.
Proof.
  intros hA hB ha ha1 hB1 ha1' hb1.
  eapply peta_conv_ty_sym. 2: (apply conv_sigma' ; eassumption).
  constructor.
  - assumption.
  - eapply peta_conv_ext. all: eassumption.
  - eapply peta_conv_ty. all: eassumption.
  - eapply peta_conv_ty. 1: eassumption. eapply conv_subst1. all: eassumption.
Qed.

Lemma peta_pi1_at Γ i j A B A1 B1 t1 A3 B3 t3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lsucc i > A1 ⇛η A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ⇛η B3 : Sort j →
  Γ ⊢< lmax i j > t1 ⇛η t3 : Sigma i j A B →
  Γ ⊢< i > pi1 i j A1 B1 t1 ⇛η pi1 i j A3 B3 t3 : A.
Proof.
  intros hA hB hA1 hB1 ht1.
  eapply peta_conv_ty_sym. 2: eassumption.
  constructor.
  - assumption.
  - eapply peta_conv_ext. all: eassumption.
  - eapply peta_conv_ty. 1: eassumption. apply conv_sigma'. all: assumption.
Qed.

Lemma peta_pi2_at Γ i j A B t A1 B1 t1 A3 B3 t3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lmax i j > t ≡ t1 : Sigma i j A B →
  Γ ⊢< lsucc i > A1 ⇛η A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ⇛η B3 : Sort j →
  Γ ⊢< lmax i j > t1 ⇛η t3 : Sigma i j A B →
  Γ ⊢< j > pi2 i j A1 B1 t1 ⇛η pi2 i j A3 B3 t3 : B <[ (pi1 i j A B t) .. ].
Proof.
  intros hA hB ht hA1 hB1 ht1.
  assert (hp : Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A1 B1 t1 : A).
  { econstructor. all: eauto using validity_conv_left. }
  eapply peta_conv_ty_sym. 2: (eapply conv_subst1 ; eassumption).
  constructor.
  - assumption.
  - eapply peta_conv_ext. all: eassumption.
  - eapply peta_conv_ty. 1: eassumption. apply conv_sigma'. all: assumption.
Qed.

Lemma peta_rec_at Γ l P t P1 t1 a1 b1 P3 t3 a3 b3 :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P1 : Sort l →
  Γ ⊢< lzero > t ≡ t1 : Nat →
  Γ ,, (lzero , Nat) ⊢< lsucc l > P1 ⇛η P3 : Sort l →
  Γ ⊢< lzero > t1 ⇛η t3 : Nat →
  Γ ⊢< l > a1 ⇛η a3 : P <[ zero .. ] →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b1 ⇛η b3 : P <[ psucc ] →
  Γ ⊢< l > rec l P1 t1 a1 b1 ⇛η rec l P3 t3 a3 b3 : P <[ t .. ].
Proof.
  intros hP ht hP1 ht1 ha1 hb1.
  eapply peta_conv_ty_sym. 2: (eapply conv_subst1 ; eassumption).
  constructor.
  - assumption.
  - assumption.
  - eapply peta_conv_ty. 1: eassumption.
    eapply conv_subst1. 1: eassumption.
    apply conv_refl. constructor. eauto using validity_conv_ctx, ctx_nat_inv.
  - eapply peta_conv_ext. 2: eassumption.
    eapply peta_conv_ty. 1: eassumption. apply conv_psucc. assumption.
Qed.

(** ** The diamond property (Theorem 5.5) *)

(** Inversion of [pcong] for each constructor. *)

Lemma pc_pi_inv Γ l i j A B c T :
  pcong Γ l (Pi i j A B) c T →
  ∃ A' B', c = Pi i j A' B' ∧
    Γ ⊢< lsucc i > A ⇛η A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j ∧
    l = lsucc (lmax i j) ∧
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)).
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pc_sigma_inv Γ l i j A B c T :
  pcong Γ l (Sigma i j A B) c T →
  ∃ A' B', c = Sigma i j A' B' ∧
    Γ ⊢< lsucc i > A ⇛η A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j ∧
    l = lsucc (lmax i j) ∧
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)).
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pc_lam_inv Γ l i j A B t c T :
  pcong Γ l (lam i j A B t) c T →
  ∃ A' B' t', c = lam i j A' B' t' ∧
    Γ ⊢< lsucc i > A ⇛η A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j ∧
    Γ ,, (i , A) ⊢< j > t ⇛η t' : B ∧
    l = lmax i j ∧
    Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j).
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pc_app_inv Γ l i j A B t u c T :
  pcong Γ l (app i j A B t u) c T →
  ∃ A' B' t' u', c = app i j A' B' t' u' ∧
    Γ ⊢< lsucc i > A ⇛η A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j ∧
    Γ ⊢< lmax i j > t ⇛η t' : Pi i j A B ∧
    Γ ⊢< i > u ⇛η u' : A ∧
    l = j ∧
    Γ ⊢< lsucc j > T ≡ B <[ u .. ] : Sort j.
Proof.
  intros h. inversion h. subst. eauto 15.
Qed.

Lemma pc_pair_inv Γ l i j A B a b c T :
  pcong Γ l (pair i j A B a b) c T →
  ∃ A' B' a' b', c = pair i j A' B' a' b' ∧
    Γ ⊢< lsucc i > A ⇛η A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j ∧
    Γ ⊢< i > a ⇛η a' : A ∧
    Γ ⊢< j > b ⇛η b' : B <[ a .. ] ∧
    l = lmax i j ∧
    Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j).
Proof.
  intros h. inversion h. subst. eauto 15.
Qed.

Lemma pc_pi1_inv Γ l i j A B t c T :
  pcong Γ l (pi1 i j A B t) c T →
  ∃ A' B' t', c = pi1 i j A' B' t' ∧
    Γ ⊢< lsucc i > A ⇛η A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j ∧
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B ∧
    l = i ∧
    Γ ⊢< lsucc i > T ≡ A : Sort i.
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pc_pi2_inv Γ l i j A B t c T :
  pcong Γ l (pi2 i j A B t) c T →
  ∃ A' B' t', c = pi2 i j A' B' t' ∧
    Γ ⊢< lsucc i > A ⇛η A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j ∧
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B ∧
    l = j ∧
    Γ ⊢< lsucc j > T ≡ B <[ (pi1 i j A B t) .. ] : Sort j.
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pc_succ_inv Γ l t c T :
  pcong Γ l (succ t) c T →
  ∃ t', c = succ t' ∧
    Γ ⊢< lzero > t ⇛η t' : Nat ∧
    l = lzero ∧
    Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero.
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pc_rec_inv Γ l k P t a b c T :
  pcong Γ l (rec k P t a b) c T →
  ∃ P' t' a' b', c = rec k P' t' a' b' ∧
    Γ ,, (lzero , Nat) ⊢< lsucc k > P ⇛η P' : Sort k ∧
    Γ ⊢< lzero > t ⇛η t' : Nat ∧
    Γ ⊢< k > a ⇛η a' : P <[ zero .. ] ∧
    Γ ,, (lzero , Nat) ,, (k , P) ⊢< k > b ⇛η b' : P <[ psucc ] ∧
    l = k ∧
    Γ ⊢< lsucc k > T ≡ P <[ t .. ] : Sort k.
Proof.
  intros h. inversion h. subst. eauto 15.
Qed.

Lemma pc_atom_inv Γ l t c T :
  pcong Γ l t c T →
  match t with
  | var _ | Sort _ | Unit _ | star _ | Nat | zero => c = t
  | _ => True
  end.
Proof.
  intros h. destruct h. all: reflexivity.
Qed.

(** Theorem 5.5 *)
Theorem peta_diamond Γ l t t1 t2 T :
  Γ ⊢< l > t ⇛η t1 : T →
  Γ ⊢< l > t ⇛η t2 : T →
  ∃ t3, Γ ⊢< l > t1 ⇛η t3 : T ∧ Γ ⊢< l > t2 ⇛η t3 : T.
Proof.
  induction t in Γ, l, T, t1, t2 |- * ; intros h1 h2.
  all: destruct (peta_inv _ _ _ _ _ h1) as (H1 & c1 & -> & hH1 & hc1).
  all: destruct (peta_inv _ _ _ _ _ h2) as (H2 & c2 & -> & hH2 & hc2).
  all: enough (hc3 : ∃ c3, Γ ⊢< l > c1 ⇛η c3 : T ∧ Γ ⊢< l > c2 ⇛η c3 : T) by (
    destruct hc3 as (c3 & h13 & h23) ;
    exists (etas H2 (etas H1 c3)) ; split ; [
      apply peta_stack_r ; [ apply peta_stack | ] ; assumption
    | apply peta_stack ; [ apply peta_stack_r | ] ; assumption ]).
  all: try solve [
    pose proof (pc_atom_inv _ _ _ _ _ hc1) as e1 ; pose proof (pc_atom_inv _ _ _ _ _ hc2) as e2 ;
    cbn in e1, e2 ; subst ; eexists ; split ; eapply pcong_peta ; eassumption ].
  - (* Π *)
    destruct (pc_pi_inv _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & -> & hA1 & hB1 & -> & hT).
    destruct (pc_pi_inv _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & -> & hA2 & hB2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hA1 hA2) as (A3 & hA13 & hA23).
    destruct (IHt2 _ _ _ _ _ hB1 hB2) as (B3 & hB13 & hB23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_pi_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* λ *)
    destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & s2 & -> & hA2 & hB2 & hs2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hA1 hA2) as (A3 & hA13 & hA23).
    destruct (IHt2 _ _ _ _ _ hB1 hB2) as (B3 & hB13 & hB23).
    destruct (IHt3 _ _ _ _ _ hs1 hs2) as (s3 & hs13 & hs23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_lam_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* application *)
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & s1 & u1 & -> & hA1 & hB1 & hs1 & hu1 & -> & hT).
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & s2 & u2 & -> & hA2 & hB2 & hs2 & hu2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hA1 hA2) as (A3 & hA13 & hA23).
    destruct (IHt2 _ _ _ _ _ hB1 hB2) as (B3 & hB13 & hB23).
    destruct (IHt3 _ _ _ _ _ hs1 hs2) as (s3 & hs13 & hs23).
    destruct (IHt4 _ _ _ _ _ hu1 hu2) as (u3 & hu13 & hu23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_app_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* Σ *)
    destruct (pc_sigma_inv _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & -> & hA1 & hB1 & -> & hT).
    destruct (pc_sigma_inv _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & -> & hA2 & hB2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hA1 hA2) as (A3 & hA13 & hA23).
    destruct (IHt2 _ _ _ _ _ hB1 hB2) as (B3 & hB13 & hB23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_sigma_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* pair *)
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & a1 & b1 & -> & hA1 & hB1 & ha1 & hb1 & -> & hT).
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & a2 & b2 & -> & hA2 & hB2 & ha2 & hb2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hA1 hA2) as (A3 & hA13 & hA23).
    destruct (IHt2 _ _ _ _ _ hB1 hB2) as (B3 & hB13 & hB23).
    destruct (IHt3 _ _ _ _ _ ha1 ha2) as (a3 & ha13 & ha23).
    destruct (IHt4 _ _ _ _ _ hb1 hb2) as (b3 & hb13 & hb23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_pair_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* first projection *)
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & s2 & -> & hA2 & hB2 & hs2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hA1 hA2) as (A3 & hA13 & hA23).
    destruct (IHt2 _ _ _ _ _ hB1 hB2) as (B3 & hB13 & hB23).
    destruct (IHt3 _ _ _ _ _ hs1 hs2) as (s3 & hs13 & hs23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_pi1_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* second projection *)
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & s2 & -> & hA2 & hB2 & hs2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hA1 hA2) as (A3 & hA13 & hA23).
    destruct (IHt2 _ _ _ _ _ hB1 hB2) as (B3 & hB13 & hB23).
    destruct (IHt3 _ _ _ _ _ hs1 hs2) as (s3 & hs13 & hs23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_pi2_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* successor *)
    destruct (pc_succ_inv _ _ _ _ _ hc1) as (s1 & -> & hs1 & -> & hT).
    destruct (pc_succ_inv _ _ _ _ _ hc2) as (s2 & -> & hs2 & _ & _).
    destruct (IHt _ _ _ _ _ hs1 hs2) as (s3 & hs13 & hs23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ constructor ; eassumption | eassumption ].
  - (* recursor *)
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc1) as (P1 & n1 & a1 & b1 & -> & hP1 & hn1 & ha1 & hb1 & -> & hT).
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc2) as (P2 & n2 & a2 & b2 & -> & hP2 & hn2 & ha2 & hb2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hP1 hP2) as (P3 & hP13 & hP23).
    destruct (IHt2 _ _ _ _ _ hn1 hn2) as (n3 & hn13 & hn23).
    destruct (IHt3 _ _ _ _ _ ha1 ha2) as (a3 & ha13 & ha23).
    destruct (IHt4 _ _ _ _ _ hb1 hb2) as (b3 & hb13 & hb23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_rec_at | eassumption ].
    all: eauto using peta_conv_sound.
Qed.

(** ** Further properties (Section 5.3)

  Substitution (Lemma 5.6) is shown above, since the formalisation uses it for context
  conversion. *)

(** ** No expansions at [Nat] (Remark 5.7) *)

Lemma peta_nat_cong `{HI : Injectivity} Γ l t v T :
  Γ ⊢< l > t ⇛η v : T →
  Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero →
  pcong Γ l t v T.
Proof.
  intros h hT.
  destruct (peta_inv _ _ _ _ _ h) as (Hs & c & -> & hH & hc).
  destruct hH as [| h' Hs hh hH].
  - assumption.
  - exfalso. eapply neg_form_nat. all: eassumption.
Qed.

Lemma peta_zero_inv `{HI : Injectivity} Γ l v T :
  Γ ⊢< l > zero ⇛η v : T →
  v = zero.
Proof.
  intros h.
  destruct (peta_inv _ _ _ _ _ h) as (Hs & c & -> & hH & hc).
  inversion hc. subst.
  destruct hH as [| h' Hs hh hH].
  - reflexivity.
  - exfalso. eapply neg_form_nat. all: eassumption.
Qed.

Lemma peta_succ_inv `{HI : Injectivity} Γ l n v T :
  Γ ⊢< l > succ n ⇛η v : T →
  ∃ n', v = succ n' ∧ Γ ⊢< lzero > n ⇛η n' : Nat.
Proof.
  intros h.
  destruct (peta_inv _ _ _ _ _ h) as (Hs & c & -> & hH & hc).
  inversion hc. subst.
  destruct hH as [| h' Hs hh hH].
  - eexists. split. 1: reflexivity. assumption.
  - exfalso. eapply neg_form_nat. all: eassumption.
Qed.

(** Sequences of parallel η-expansions. *)
Notation "Γ ⊢< l > t ⇛η* u : T" := (clos_refl_trans term (λ a b, Γ ⊢< l > a ⇛η b : T) t u)
  (at level 50, l, t, u, T at next level).

(** Introductions *)
Definition is_intro (t : term) : bool :=
  match t with
  | lam _ _ _ _ _ | pair _ _ _ _ _ _ | star _ => true
  | _ => false
  end.

Definition is_lam (t : term) : bool :=
  match t with
  | lam _ _ _ _ _ => true
  | _ => false
  end.

Definition is_pair (t : term) : bool :=
  match t with
  | pair _ _ _ _ _ _ => true
  | _ => false
  end.

Definition is_nat_intro (t : term) : bool :=
  match t with
  | zero | succ _ => true
  | _ => false
  end.

Lemma is_intro_eta h t :
  is_neg_canonical h →
  is_intro (eta_exp h t) = true.
Proof.
  intros []. all: reflexivity.
Qed.

(** ** Shapes of type formers *)

Inductive tshape :=
| ts_sort (k : level)
| ts_pi (i j : level)
| ts_sigma (i j : level)
| ts_unit (k : level)
| ts_nat.

Definition shape (t : term) : option tshape :=
  match t with
  | Sort k => Some (ts_sort k)
  | Pi i j _ _ => Some (ts_pi i j)
  | Sigma i j _ _ => Some (ts_sigma i j)
  | Unit k => Some (ts_unit k)
  | Nat => Some ts_nat
  | _ => None
  end.

Lemma canonical_shape C :
  canonical C →
  ∃ s, shape C = Some s.
Proof.
  intros []. all: eexists. all: reflexivity.
Qed.

Lemma shape_canonical C s :
  shape C = Some s →
  canonical C.
Proof.
  destruct C. all: cbn. all: try discriminate. all: constructor.
Qed.

Lemma pcong_shape_eq Γ l t c T :
  pcong Γ l t c T →
  shape c = shape t.
Proof.
  intros h. destruct h. all: reflexivity.
Qed.

Lemma etas_cons_intro h H c :
  is_neg_canonical h →
  is_intro (etas (h :: H) c) = true.
Proof.
  intros hh. cbn. apply is_intro_eta. assumption.
Qed.

Lemma intro_shape t :
  is_intro t = true →
  shape t = None.
Proof.
  destruct t. all: cbn. all: congruence.
Qed.

Lemma intro_spine t :
  is_intro t = true →
  spine t →
  False.
Proof.
  intros e h. destruct h. all: discriminate.
Qed.

(** A step of [⇛η] towards a term which is not an introduction is given by a
  congruence rule followed by conversions. *)
Lemma peta_nointro Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  is_intro u = false →
  pcong Γ l t u T.
Proof.
  intros h hu.
  destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  destruct hH as [| h' H [hh _] _].
  - assumption.
  - rewrite etas_cons_intro in hu. 1: discriminate. assumption.
Qed.

Lemma shape_nointro t s :
  shape t = Some s →
  is_intro t = false.
Proof.
  destruct t. all: cbn. all: congruence.
Qed.

Lemma spine_nointro t :
  spine t →
  is_intro t = false.
Proof.
  intros h. destruct h. all: reflexivity.
Qed.

Lemma peta_star_inv_shape Γ l t u T s :
  Γ ⊢< l > t ⇛η* u : T →
  shape u = Some s →
  shape t = Some s.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - auto.
  - intros e. specialize (ih e).
    pose proof (peta_nointro _ _ _ _ _ h1 (shape_nointro _ _ ih)) as hc.
    rewrite <- (pcong_shape_eq _ _ _ _ _ hc). assumption.
Qed.

Lemma annirr_shape Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  shape t = shape u.
Proof.
  intros h. induction h. all: auto.
Qed.

Section EtaStar.

Context `{HI : Injectivity}.

Lemma peta_star_conv_ty Γ l t u A B :
  Γ ⊢< l > t ⇛η* u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t ⇛η* u : B.
Proof.
  intros h hAB. induction h.
  - apply rt_step. eapply peta_conv_ty. all: eassumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma peta_star_conv_ctx Γ Δ l t u T :
  Γ ⊢< l > t ⇛η* u : T →
  ⊢ Γ ≡ Δ →
  Δ ⊢< l > t ⇛η* u : T.
Proof.
  intros h hc. induction h.
  - apply rt_step. eapply peta_conv_ctx. all: eassumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma peta_star_ext Γ i A A' l t u T :
  Γ ,, (i , A) ⊢< l > t ⇛η* u : T →
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A') ⊢< l > t ⇛η* u : T.
Proof.
  intros h hA. eapply peta_star_conv_ctx. 1: eassumption. apply ctx_conv_ext. assumption.
Qed.

Lemma red_eta_star_peta_star Γ l T t u :
  Γ ⊢< l > t →η* u : T →
  Γ ⊢< l > t ⇛η* u : T.
Proof.
  intros h. induction h.
  - apply rt_step. apply red_eta_peta. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma peta_star_typing_l Γ l t u T :
  Γ ⊢< l > u : T →
  Γ ⊢< l > t ⇛η* u : T →
  Γ ⊢< l > t : T.
Proof.
  intros hu h. induction h.
  - eapply peta_typing_l. eassumption.
  - assumption.
  - auto.
Qed.

(** ** Inversion of [⇛η*] towards terms which are not introductions (Lemma 5.8)

  Part (2) for each of the constructors concerned, and part (1) for type formers
  ([peta_star_inv_shape], below) and part (3) ([peta_star_spine]). *)

Lemma peta_star_inv_var Γ l v x T :
  Γ ⊢< l > v ⇛η* var x : T →
  v = var x.
Proof.
  intros h. apply clos_rt_rtn1_iff in h.
  remember (var x) as u eqn:e. induction h as [| y z h1 h ih].
  - reflexivity.
  - subst. pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst. auto.
Qed.

Lemma peta_star_inv_zero Γ l v T :
  Γ ⊢< l > v ⇛η* zero : T →
  v = zero.
Proof.
  intros h. apply clos_rt_rtn1_iff in h.
  remember zero as u eqn:e. induction h as [| y z h1 h ih].
  - reflexivity.
  - subst. pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst. auto.
Qed.

Lemma peta_star_inv_succ Γ l v w T :
  Γ ⊢< l > v ⇛η* succ w : T →
  ∃ v', v = succ v' ∧ Γ ⊢< lzero > v' ⇛η* w : Nat.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (succ w) as u eqn:e. induction h as [| v v1 u h1 h ih] in w, e |- *.
  - subst. eexists. split. 1: reflexivity. apply rt_refl.
  - subst. destruct (ih _ eq_refl) as (v' & -> & hv').
    pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst.
    eexists. split. 1: reflexivity.
    eapply rt_trans. 2: eassumption. apply rt_step. assumption.
Qed.

Lemma peta_star_inv_app Γ l v i j A B t u T :
  Γ ⊢< l > v ⇛η* app i j A B t u : T →
  ∃ A0 B0 t0 u0, v = app i j A0 B0 t0 u0 ∧
    Γ ⊢< lsucc i > A0 ⇛η* A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ⇛η* B : Sort j ∧
    Γ ⊢< lmax i j > t0 ⇛η* t : Pi i j A0 B0 ∧
    Γ ⊢< i > u0 ⇛η* u : A0.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (app i j A B t u) as w eqn:e. induction h as [| v v1 w h1 h ih] in A, B, t, u, e |- *.
  - subst. do 4 eexists. split. 1: reflexivity. repeat split. all: apply rt_refl.
  - subst. destruct (ih _ _ _ _ eq_refl) as (A1 & B1 & t1 & u1 & -> & hA & hB & ht & hu).
    pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst.
    rename A0 into A0', B0 into B0'.
    match goal with
    | hA0 : _ ⊢< _ > ?A0 ⇛η A1 : _, hB0 : _ ⊢< _ > ?B0 ⇛η B1 : _,
      ht0 : _ ⊢< _ > ?t0 ⇛η t1 : _, hu0 : _ ⊢< _ > ?u0 ⇛η u1 : _ |- _ =>
      assert (hAA : Γ ⊢< lsucc i > A0 ≡ A1 : Sort i) by (apply peta_conv_sound ; exact hA0) ;
      assert (hBB : Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B1 : Sort j) by (apply peta_conv_sound ; exact hB0) ;
      exists A0, B0, t0, u0
    end.
    split. 1: reflexivity. split. 2: split. 3: split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty. 1: eassumption.
      apply conv_sym. apply conv_pi'. all: assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty. 1: eassumption. apply conv_sym. assumption.
Qed.

Lemma peta_star_inv_pi1 Γ l v i j A B t T :
  Γ ⊢< l > v ⇛η* pi1 i j A B t : T →
  ∃ A0 B0 t0, v = pi1 i j A0 B0 t0 ∧
    Γ ⊢< lsucc i > A0 ⇛η* A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ⇛η* B : Sort j ∧
    Γ ⊢< lmax i j > t0 ⇛η* t : Sigma i j A0 B0.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (pi1 i j A B t) as w eqn:e. induction h as [| v v1 w h1 h ih] in A, B, t, e |- *.
  - subst. do 3 eexists. split. 1: reflexivity. repeat split. all: apply rt_refl.
  - subst. destruct (ih _ _ _ eq_refl) as (A1 & B1 & t1 & -> & hA & hB & ht).
    pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst.
    match goal with
    | hA0 : _ ⊢< _ > ?A0 ⇛η A1 : _, hB0 : _ ⊢< _ > ?B0 ⇛η B1 : _,
      ht0 : _ ⊢< _ > ?t0 ⇛η t1 : _ |- _ =>
      assert (hAA : Γ ⊢< lsucc i > A0 ≡ A1 : Sort i) by (apply peta_conv_sound ; exact hA0) ;
      assert (hBB : Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B1 : Sort j) by (apply peta_conv_sound ; exact hB0) ;
      exists A0, B0, t0
    end.
    split. 1: reflexivity. split. 2: split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty. 1: eassumption.
      apply conv_sym. apply conv_sigma'. all: assumption.
Qed.

Lemma peta_star_inv_pi2 Γ l v i j A B t T :
  Γ ⊢< l > v ⇛η* pi2 i j A B t : T →
  ∃ A0 B0 t0, v = pi2 i j A0 B0 t0 ∧
    Γ ⊢< lsucc i > A0 ⇛η* A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ⇛η* B : Sort j ∧
    Γ ⊢< lmax i j > t0 ⇛η* t : Sigma i j A0 B0.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (pi2 i j A B t) as w eqn:e. induction h as [| v v1 w h1 h ih] in A, B, t, e |- *.
  - subst. do 3 eexists. split. 1: reflexivity. repeat split. all: apply rt_refl.
  - subst. destruct (ih _ _ _ eq_refl) as (A1 & B1 & t1 & -> & hA & hB & ht).
    pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst.
    match goal with
    | hA0 : _ ⊢< _ > ?A0 ⇛η A1 : _, hB0 : _ ⊢< _ > ?B0 ⇛η B1 : _,
      ht0 : _ ⊢< _ > ?t0 ⇛η t1 : _ |- _ =>
      assert (hAA : Γ ⊢< lsucc i > A0 ≡ A1 : Sort i) by (apply peta_conv_sound ; exact hA0) ;
      assert (hBB : Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B1 : Sort j) by (apply peta_conv_sound ; exact hB0) ;
      exists A0, B0, t0
    end.
    split. 1: reflexivity. split. 2: split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty. 1: eassumption.
      apply conv_sym. apply conv_sigma'. all: assumption.
Qed.

Lemma peta_star_inv_rec Γ l v k P t a b T :
  Γ ⊢< l > v ⇛η* rec k P t a b : T →
  ∃ P0 t0 a0 b0, v = rec k P0 t0 a0 b0 ∧
    Γ ,, (lzero , Nat) ⊢< lsucc k > P0 ⇛η* P : Sort k ∧
    Γ ⊢< lzero > t0 ⇛η* t : Nat ∧
    Γ ⊢< k > a0 ⇛η* a : P0 <[ zero .. ] ∧
    Γ ,, (lzero , Nat) ,, (k , P0) ⊢< k > b0 ⇛η* b : P0 <[ psucc ].
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (rec k P t a b) as w eqn:e. induction h as [| v v1 w h1 h ih] in P, t, a, b, e |- *.
  - subst. do 4 eexists. split. 1: reflexivity. repeat split. all: apply rt_refl.
  - subst. destruct (ih _ _ _ _ eq_refl) as (P1 & t1 & a1 & b1 & -> & hP & ht & ha & hb).
    pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst.
    match goal with
    | hP0 : _ ⊢< _ > ?P0 ⇛η P1 : _, ht0 : _ ⊢< _ > ?t0 ⇛η t1 : _,
      ha0 : _ ⊢< _ > ?a0 ⇛η a1 : _, hb0 : _ ⊢< _ > ?b0 ⇛η b1 : _ |- _ =>
      assert (hPP : Γ ,, (lzero , Nat) ⊢< lsucc k > P0 ≡ P1 : Sort k) by (apply peta_conv_sound ; exact hP0) ;
      exists P0, t0, a0, b0
    end.
    split. 1: reflexivity. split. 2: split. 3: split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty. 1: eassumption.
      apply conv_sym. eapply conv_subst1. 1: eassumption.
      apply conv_refl. constructor. eapply validity_ty_ctx. eapply peta_typing_l. eassumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty.
      * eapply peta_star_ext. 1: eassumption. apply conv_sym. assumption.
      * apply conv_sym. apply conv_psucc. assumption.
Qed.

(** If the target is a spine, so is the source. *)
Lemma peta_spine Γ l v w T :
  Γ ⊢< l > v ⇛η w : T →
  spine w →
  spine v.
Proof.
  intros h hw. induction hw in Γ, l, v, T, h |- *.
  all: pose proof (peta_nointro _ _ _ _ _ h eq_refl) as hc.
  all: inversion hc ; subst.
  all: constructor.
  all: eapply IHhw ; eassumption.
Qed.

Lemma peta_star_spine Γ l v w T :
  Γ ⊢< l > v ⇛η* w : T →
  spine w →
  spine v.
Proof.
  intros h. induction h. all: eauto using peta_spine.
Qed.

(** ** Expansions of spines (Lemma 5.9) *)

Lemma red_beta_star_congr (f : term → term) t t' :
  (∀ u u', u →β u' → f u →β f u') →
  t →β* t' →
  f t →β* f t'.
Proof.
  intros hf h. induction h.
  - apply rt_step. auto.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma neg_forms_pi Γ i j A B H :
  neg_forms Γ (Pi i j A B) H →
  Γ ⊢< lsucc (lmax i j) > Pi i j A B : Sort (lmax i j) →
  Forall (λ h, ∃ i' j' A' B', h = Pi i' j' A' B') H.
Proof.
  intros hH hT. eapply Forall_impl. 2: exact hH.
  intros h hh.
  assert (hc : canonical_conv Γ (Pi i j A B) h).
  { eapply neg_form_canonical. 1: eassumption. 1: constructor. apply conv_refl. eassumption. }
  inversion hc. eauto.
Qed.

Lemma neg_forms_sigma Γ i j A B H :
  neg_forms Γ (Sigma i j A B) H →
  Γ ⊢< lsucc (lmax i j) > Sigma i j A B : Sort (lmax i j) →
  Forall (λ h, ∃ i' j' A' B', h = Sigma i' j' A' B') H.
Proof.
  intros hH hT. eapply Forall_impl. 2: exact hH.
  intros h hh.
  assert (hc : canonical_conv Γ (Sigma i j A B) h).
  { eapply neg_form_canonical. 1: eassumption. 1: constructor. apply conv_refl. eassumption. }
  inversion hc. eauto.
Qed.

(** Lemma 5.9: a parallel η-expansion of a spine is an iterated expansion of a term
  that β-reduces to a spine. *)
Lemma peta_spine_etas Γ l S u T :
  spine S →
  Γ ⊢< l > S ⇛η u : T →
  ∃ H c S', u = etas H c ∧ neg_forms Γ T H ∧ spine S' ∧ c →β* S'.
Proof.
  intros hS. induction hS in Γ, l, u, T |- *. all: intros h.
  all: destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  all: exists H, c.
  - pose proof (pc_atom_inv _ _ _ _ _ hc) as e. cbn in e. subst.
    exists (var x). refine (conj eq_refl (conj hH (conj _ _))).
    + constructor.
    + apply rt_refl.
  - inversion hc. subst.
    destruct (IHhS _ _ _ _ ltac:(eassumption)) as (H1 & c1 & S1 & -> & hH1 & hS1 & hc1).
    assert (hPi : Γ ⊢< lsucc (lmax i j) > Pi i j A B : Sort (lmax i j)).
    { eapply validity_ty_ty. eapply peta_typing_l. eassumption. }
    destruct (app_etas H1 c1 i j A' B' u' (neg_forms_pi _ _ _ _ _ _ hH1 hPi))
      as (i' & j' & A'' & B'' & happ).
    exists (app i' j' A'' B'' S1 u'). refine (conj eq_refl (conj hH (conj _ _))).
    + constructor. assumption.
    + eapply rt_trans. 1: exact happ.
      apply (red_beta_star_congr (λ x, app i' j' A'' B'' x u')). 2: assumption.
      intros. apply beta_app_3. assumption.
  - inversion hc. subst.
    destruct (IHhS _ _ _ _ ltac:(eassumption)) as (H1 & c1 & S1 & -> & hH1 & hS1 & hc1).
    assert (hSig : Γ ⊢< lsucc (lmax i j) > Sigma i j A B : Sort (lmax i j)).
    { eapply validity_ty_ty. eapply peta_typing_l. eassumption. }
    destruct (pi1_etas H1 c1 i j A' B' (neg_forms_sigma _ _ _ _ _ _ hH1 hSig))
      as (i' & j' & A'' & B'' & hp).
    exists (pi1 i' j' A'' B'' S1). refine (conj eq_refl (conj hH (conj _ _))).
    + constructor. assumption.
    + eapply rt_trans. 1: exact hp.
      apply (red_beta_star_congr (λ x, pi1 i' j' A'' B'' x)). 2: assumption.
      intros. apply beta_pi1_3. assumption.
  - inversion hc. subst.
    destruct (IHhS _ _ _ _ ltac:(eassumption)) as (H1 & c1 & S1 & -> & hH1 & hS1 & hc1).
    assert (hSig : Γ ⊢< lsucc (lmax i j) > Sigma i j A B : Sort (lmax i j)).
    { eapply validity_ty_ty. eapply peta_typing_l. eassumption. }
    destruct (pi2_etas H1 c1 i j A' B' (neg_forms_sigma _ _ _ _ _ _ hH1 hSig))
      as (i' & j' & A'' & B'' & hp).
    exists (pi2 i' j' A'' B'' S1). refine (conj eq_refl (conj hH (conj _ _))).
    + constructor. assumption.
    + eapply rt_trans. 1: exact hp.
      apply (red_beta_star_congr (λ x, pi2 i' j' A'' B'' x)). 2: assumption.
      intros. apply beta_pi2_3. assumption.
  - inversion hc. subst.
    destruct (IHhS _ _ _ _ ltac:(eassumption)) as (H1 & c1 & S1 & -> & hH1 & hS1 & hc1).
    destruct hH1 as [| h1 H1 hh1 _].
    2:{ exfalso. eapply neg_form_nat. 1: exact hh1.
        apply conv_refl. constructor. eapply validity_ty_ctx. eapply peta_typing_l. eassumption. }
    eexists (rec _ _ S1 _ _). refine (conj eq_refl (conj hH (conj _ _))).
    + constructor. assumption.
    + cbn [etas]. apply (red_beta_star_congr (λ x, rec _ _ x _ _)). 2: eassumption.
      intros. apply beta_rec_2. assumption.
Qed.

End EtaStar.

End Make.
