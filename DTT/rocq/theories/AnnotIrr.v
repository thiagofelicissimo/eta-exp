(** * Annotation irrelevance (Section 3.2) *)

From Stdlib Require Import Utf8 List Arith Lia Setoid Morphisms.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require NegativeTypes.

Module Make (Import L : Levels).

Include NegativeTypes.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

Reserved Notation "Γ ⊢< l > t ≈ u : T" (at level 50, l, t, u, T at next level).

(** Definition 3.3. The annotations of abstractions, applications, pairs and
  projections are compared by conversion, and the other immediate subterms, including
  the arguments of type formers and the motives of recursors, by annotation irrelevance. *)
Inductive annirr : ctx → level → term → term → term → Prop :=

| ai_var Γ x l A :
    ⊢ Γ →
    Γ ∋< l > x : A →
    Γ ⊢< l > var x ≈ var x : A

| ai_sort Γ l :
    ⊢ Γ →
    Γ ⊢< lsucc (lsucc l) > Sort l ≈ Sort l : Sort (lsucc l)

| ai_pi Γ i j A B A' B' :
    Γ ⊢< lsucc i > A ≈ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≈ B' : Sort j →
    Γ ⊢< lsucc (lmax i j) > Pi i j A B ≈ Pi i j A' B' : Sort (lmax i j)

| ai_lam Γ i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ,, (i , A) ⊢< j > t ≈ t' : B →
    Γ ⊢< lmax i j > lam i j A B t ≈ lam i j A' B' t' : Pi i j A B

| ai_app Γ i j A B t u A' B' t' u' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< lmax i j > t ≈ t' : Pi i j A B →
    Γ ⊢< i > u ≈ u' : A →
    Γ ⊢< j > app i j A B t u ≈ app i j A' B' t' u' : B <[ u .. ]

| ai_sigma Γ i j A B A' B' :
    Γ ⊢< lsucc i > A ≈ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≈ B' : Sort j →
    Γ ⊢< lsucc (lmax i j) > Sigma i j A B ≈ Sigma i j A' B' : Sort (lmax i j)

| ai_pair Γ i j A B a b A' B' a' b' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< i > a ≈ a' : A →
    Γ ⊢< j > b ≈ b' : B <[ a .. ] →
    Γ ⊢< lmax i j > pair i j A B a b ≈ pair i j A' B' a' b' : Sigma i j A B

| ai_pi1 Γ i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< lmax i j > t ≈ t' : Sigma i j A B →
    Γ ⊢< i > pi1 i j A B t ≈ pi1 i j A' B' t' : A

| ai_pi2 Γ i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< lmax i j > t ≈ t' : Sigma i j A B →
    Γ ⊢< j > pi2 i j A B t ≈ pi2 i j A' B' t' : B <[ (pi1 i j A B t) .. ]

| ai_unit Γ l :
    ⊢ Γ →
    Γ ⊢< lsucc l > Unit l ≈ Unit l : Sort l

| ai_star Γ l :
    ⊢ Γ →
    Γ ⊢< l > star l ≈ star l : Unit l

| ai_nat Γ :
    ⊢ Γ →
    Γ ⊢< lsucc lzero > Nat ≈ Nat : Sort lzero

| ai_zero Γ :
    ⊢ Γ →
    Γ ⊢< lzero > zero ≈ zero : Nat

| ai_succ Γ t t' :
    Γ ⊢< lzero > t ≈ t' : Nat →
    Γ ⊢< lzero > succ t ≈ succ t' : Nat

| ai_rec Γ l P t a b P' t' a' b' :
    Γ ,, (lzero , Nat) ⊢< lsucc l > P ≈ P' : Sort l →
    Γ ⊢< lzero > t ≈ t' : Nat →
    Γ ⊢< l > a ≈ a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b ≈ b' : P <[ psucc ] →
    Γ ⊢< l > rec l P t a b ≈ rec l P' t' a' b' : P <[ t .. ]

| ai_conv Γ l t t' A B :
    Γ ⊢< l > t ≈ t' : A →
    Γ ⊢< lsucc l > A ≡ B : Sort l →
    Γ ⊢< l > t ≈ t' : B

where "Γ ⊢< l > t ≈ u : T" := (annirr Γ l t u T).

(** ** Lemma 3.4 *)

(** Lemma 3.4(1) *)
Lemma annirr_refl Γ l t T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ≈ t : T.
Proof.
  induction 1.
  all: eauto using annirr, conv_refl.
Qed.

(** Lemma 3.4(4) *)
Lemma annirr_conv Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  induction 1.
  all: try solve [ econstructor ; eauto using validity_conv_left, typing ].
  all: try solve [ apply conv_refl ; eauto using typing ].
Qed.

Lemma annirr_typing_l Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  Γ ⊢< l > t : T.
Proof.
  intros h. eapply validity_conv_left. apply annirr_conv. eassumption.
Qed.

Lemma annirr_typing_r Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  Γ ⊢< l > u : T.
Proof.
  intros h. eapply validity_conv_right. apply annirr_conv. eassumption.
Qed.

Lemma annirr_ctx Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  ⊢ Γ.
Proof.
  intros h. eapply validity_ty_ctx. eapply annirr_typing_l. eassumption.
Qed.

Lemma meta_conv_ai Γ l t u A B :
  Γ ⊢< l > t ≈ u : A →
  A = B →
  Γ ⊢< l > t ≈ u : B.
Proof.
  intros ? ->. assumption.
Qed.

(** Adds the typing of the left-hand sides of the hypotheses of annotation
  irrelevance and conversion, as well as of the annotations. *)
Ltac ai_typing :=
  repeat match goal with
  | h : ?G ⊢< ?l > ?t ≈ ?u : ?T |- _ =>
    lazymatch goal with
    | _ : G ⊢< l > t : T |- _ => fail
    | _ => pose proof (annirr_typing_l _ _ _ _ _ h)
    end
  | h : ?G ⊢< ?l > ?t ≡ ?u : ?T |- _ =>
    lazymatch goal with
    | _ : G ⊢< l > t : T |- _ => fail
    | _ => pose proof (validity_conv_left _ _ _ _ _ h)
    end
  end.

Ltac ai_ren_side :=
  solve [ eauto using conv_ren, type_ren with sidecond
        | eapply meta_conv_ai ; [ eauto using conv_ren, type_ren with sidecond | eqtac ] ].

(** Lemma 3.4(2), as stability under well-typed renamings. *)
Lemma annirr_ren Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  ∀ Δ ρ,
    ⊢ Δ →
    Δ ⊢r ρ : Γ →
    Δ ⊢< l > ρ ⋅ t ≈ ρ ⋅ u : ρ ⋅ T.
Proof.
  induction 1 ; intros Δ ρ hΔ hρ ; ai_typing ; cbn.
  all: try solve [ econstructor ; eauto using varty_ren ].
  all: try solve [ eapply meta_conv_ai ; [ econstructor ; ai_ren_side | eqtac ] ].
  - rec_ctx ai_ren_side.
    eapply meta_conv_ai. 1: econstructor. 5: eqtac.
    all: ai_ren_side.
Qed.

(** ** Substitution (Lemma 3.6) *)

(** Annotation irrelevance, extended pointwise to substitutions (Section 2.3). *)
Reserved Notation "Γ ⊢s σ ≈ τ : Δ" (at level 50, σ, τ, Δ at next level).

Inductive AISubst (Γ : ctx) : ctx → (nat → term) → (nat → term) → Prop :=
| ai_sempty (σ τ : nat → term) : Γ ⊢s σ ≈ τ : ∙
| ai_scons (σ τ : nat → term) (Δ : ctx) l A :
  Γ ⊢s (↑ >> σ) ≈ (↑ >> τ) : Δ →
  Γ ⊢< l > σ var_zero ≈ τ var_zero : A <[ ↑ >> σ ] →
  Γ ⊢s σ ≈ τ : Δ ,, (l , A)
where "Γ ⊢s σ ≈ τ : Δ" := (AISubst Γ Δ σ τ).

#[export] Instance AISubst_morphism :
  Proper (eq ==> eq ==> (`=1`) ==> (`=1`) ==> iff) AISubst.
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

Lemma autosubst_simpl_AISubst :
  ∀ Γ Δ s1 s2 s3 s4,
    SubstSimplification s1 s2 →
    SubstSimplification s3 s4 →
    Γ ⊢s s1 ≈ s3 : Δ ↔ Γ ⊢s s2 ≈ s4 : Δ.
Proof.
  intros ?????? h1 h2.
  apply AISubst_morphism. 1,2: eauto.
  - apply h1.
  - apply h2.
Qed.

#[export] Hint Rewrite -> autosubst_simpl_AISubst : rasimpl_outermost.

Lemma ai_scons_alt Γ Δ σ θ u v l A :
  Γ ⊢s σ ≈ θ : Δ →
  Γ ⊢< l > u ≈ v : A <[ σ ] →
  Γ ⊢s (u .: σ) ≈ (v .: θ) : Δ ,, (l, A).
Proof.
  intros hs hu.
  constructor.
  - erewrite autosubst_simpl_AISubst. 2,3: exact _.
    assumption.
  - cbn. rasimpl. assumption.
Qed.

Lemma AISubst_weak Γ Δ σ θ l A :
  Γ ⊢s σ ≈ θ : Δ →
  Γ ⊢< lsucc l > A : Sort l →
  Γ ,, (l, A) ⊢s (σ >> ren_term S) ≈ (θ >> ren_term S) : Δ.
Proof.
  induction 1 as [| σ θ Δ i B h ih ho] in l, A |- *.
  - constructor.
  - constructor.
    + auto.
    + eapply meta_conv_ai.
      * unfold ">>". eapply annirr_ren. 1: eassumption.
        1: econstructor ; eauto using validity_ty_ctx.
        eapply WellRen_S.
      * rasimpl. reflexivity.
Qed.

Lemma AISubst_up Γ Δ σ σ' l A :
  Γ ⊢s σ ≈ σ' : Δ →
  Γ ⊢< lsucc l > A <[ σ ] : Sort l →
  Γ ,, (l, A <[ σ ]) ⊢s up_term σ ≈ up_term σ' : Δ ,, (l, A).
Proof.
  intros h h'.
  apply ai_scons_alt.
  - apply AISubst_weak ; assumption.
  - constructor. 1: econstructor ; eauto using validity_ty_ctx.
    eapply varty_meta.
    + constructor.
    + rasimpl. reflexivity.
Qed.

Lemma AISubst_conv Γ Δ σ θ :
  Γ ⊢s σ ≈ θ : Δ →
  Γ ⊢s σ ≡ θ : Δ.
Proof.
  induction 1. all: constructor. all: eauto using annirr_conv.
Qed.

Lemma AISubst_typing Γ Δ σ θ :
  Γ ⊢s σ ≈ θ : Δ →
  Γ ⊢s σ : Δ.
Proof.
  induction 1. all: constructor. all: eauto using annirr_typing_l.
Qed.

Lemma varty_ai_subst Γ Δ σ θ x l A :
  Γ ∋< l > x : A →
  Δ ⊢s σ ≈ θ : Γ →
  Δ ⊢< l > σ x ≈ θ x : A <[ σ ].
Proof.
  intros hx hs.
  induction hs as [| σ θ Γ i B h ih ho] in x, l, A, hx |- *.
  1: inversion hx.
  inversion hx. all: subst.
  - rasimpl. assumption.
  - rasimpl. apply ih. assumption.
Qed.

Lemma AISubst_up_nat Γ Δ σ σ' :
  ⊢ Γ →
  Γ ⊢s σ ≈ σ' : Δ →
  Γ ,, (lzero , Nat) ⊢s up_term σ ≈ up_term σ' : Δ ,, (lzero , Nat).
Proof.
  intros. change Nat with (Nat <[ σ ]) at 1.
  eapply AISubst_up. 1: eassumption.
  cbn. eauto using typing.
Qed.

Lemma subst_ty_nat Γ Δ σ A :
  ⊢ Δ →
  Δ ⊢s σ : Γ →
  Γ ⊢< lsucc lzero > A : Sort lzero →
  Δ ⊢< lsucc lzero > A <[ σ ] : Sort lzero.
Proof.
  intros. eapply subst_ty. all: eauto.
Qed.

#[export] Hint Resolve AISubst_up AISubst_up_nat : binders.

Ltac ai_subst_ih :=
  match goal with
  | IH : ∀ Δ σ τ, ⊢ Δ → Δ ⊢s σ ≈ τ : _ → _ |- _ ⊢< _ > _ ≈ _ : _ =>
    eapply meta_conv_ai ; [ eapply IH ; eauto with binders | eqtac ]
  end.

Ltac subst_conv_side :=
  eapply subst_conv ; [ eauto with binders | eauto with binders | eassumption | eqtac ].

Ltac ai_subst_side :=
  first [ ai_subst_ih | subst_conv_side ].

(** Lemma 3.6 *)
Lemma annirr_subst Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  ∀ Δ σ τ,
    ⊢ Δ →
    Δ ⊢s σ ≈ τ : Γ →
    Δ ⊢< l > t <[ σ ] ≈ u <[ τ ] : T <[ σ ].
Proof.
  induction 1 ; intros Δ σ τ hΔ hσ ; ai_typing ; cbn.
  all: pose proof (AISubst_conv _ _ _ _ hσ).
  all: pose proof (AISubst_typing _ _ _ _ hσ).
  all: try solve [ eauto using varty_ai_subst ].
  all: try solve [ econstructor ; eauto ].
  all: try solve [ eapply meta_conv_ai ; [ econstructor ; ai_subst_side | eqtac ] ].
  - assert (⊢ Δ ,, (lzero , Nat)) by eauto using ctx_cons, typing.
    assert (Δ ,, (lzero , Nat) ⊢< lsucc l > P <[ up_term σ ] : Sort l) by eauto with binders.
    assert (⊢ Δ ,, (lzero , Nat) ,, (l, P <[ up_term σ ])) by eauto using ctx_cons.
    eapply meta_conv_ai. 1: econstructor. 5: eqtac.
    all: ai_subst_side.
  - econstructor.
    + ai_subst_side.
    + eapply subst_conv_sort. all: eassumption.
Qed.

(** Lemma 3.4(3), as stability under context conversion. *)

Lemma AISubst_id_conv Γ Δ :
  ⊢ Γ ≡ Δ →
  Δ ⊢s var ≈ var : Γ.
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
      apply AISubst_weak. all: assumption.
    + eapply ai_conv.
      * constructor. 1: assumption. constructor.
      * rasimpl. eapply conv_ren.
        -- exact hBA.
        -- assumption.
        -- apply WellRen_S.
        -- reflexivity.
Qed.

Lemma annirr_conv_ctx Γ Δ l t u T :
  ⊢ Γ ≡ Δ →
  Γ ⊢< l > t ≈ u : T →
  Δ ⊢< l > t ≈ u : T.
Proof.
  intros hc h.
  eapply annirr_subst with (σ := var) (τ := var) in h.
  - rasimpl in h. exact h.
  - eauto using validity_ctx_conv_right.
  - apply AISubst_id_conv. assumption.
Qed.

Lemma annirr_conv_ty_in_ctx Γ i A A' l t u T :
  Γ ,, (i , A) ⊢< l > t ≈ u : T →
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A') ⊢< l > t ≈ u : T.
Proof.
  intros h hA. eapply annirr_conv_ctx. 2: eassumption.
  constructor. 2: assumption.
  apply ctx_conv_refl. eauto using validity_conv_ctx.
Qed.

(** Weakening by one variable. *)
Lemma annirr_weak Γ l t u T i A :
  Γ ⊢< l > t ≈ u : T →
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< l > S ⋅ t ≈ S ⋅ u : S ⋅ T.
Proof.
  intros h hA. eapply annirr_ren. 1: eassumption.
  - econstructor. all: eauto using validity_ty_ctx.
  - apply WellRen_S.
Qed.

(** ** Inversion

  A derivation of annotation irrelevance ends with the congruence rule of the
  constructor of its left-hand side, followed by conversion rules. *)

Inductive ai_inv_data (Γ : ctx) (l : level) : term → term → term → Prop :=
| aiinv_var x A T :
    ⊢ Γ →
    Γ ∋< l > x : A →
    Γ ⊢< lsucc l > T ≡ A : Sort l →
    ai_inv_data Γ l (var x) (var x) T
| aiinv_sort k T :
    ⊢ Γ →
    l = lsucc (lsucc k) →
    Γ ⊢< lsucc (lsucc (lsucc k)) > T ≡ Sort (lsucc k) : Sort (lsucc (lsucc k)) →
    ai_inv_data Γ l (Sort k) (Sort k) T
| aiinv_pi i j A B A' B' T :
    Γ ⊢< lsucc i > A ≈ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≈ B' : Sort j →
    l = lsucc (lmax i j) →
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)) →
    ai_inv_data Γ l (Pi i j A B) (Pi i j A' B') T
| aiinv_lam i j A B t A' B' t' T :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ,, (i , A) ⊢< j > t ≈ t' : B →
    l = lmax i j →
    Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j) →
    ai_inv_data Γ l (lam i j A B t) (lam i j A' B' t') T
| aiinv_app i j A B t u A' B' t' u' T :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< lmax i j > t ≈ t' : Pi i j A B →
    Γ ⊢< i > u ≈ u' : A →
    l = j →
    Γ ⊢< lsucc j > T ≡ B <[ u .. ] : Sort j →
    ai_inv_data Γ l (app i j A B t u) (app i j A' B' t' u') T
| aiinv_sigma i j A B A' B' T :
    Γ ⊢< lsucc i > A ≈ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≈ B' : Sort j →
    l = lsucc (lmax i j) →
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)) →
    ai_inv_data Γ l (Sigma i j A B) (Sigma i j A' B') T
| aiinv_pair i j A B a b A' B' a' b' T :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< i > a ≈ a' : A →
    Γ ⊢< j > b ≈ b' : B <[ a .. ] →
    l = lmax i j →
    Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j) →
    ai_inv_data Γ l (pair i j A B a b) (pair i j A' B' a' b') T
| aiinv_pi1 i j A B t A' B' t' T :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< lmax i j > t ≈ t' : Sigma i j A B →
    l = i →
    Γ ⊢< lsucc i > T ≡ A : Sort i →
    ai_inv_data Γ l (pi1 i j A B t) (pi1 i j A' B' t') T
| aiinv_pi2 i j A B t A' B' t' T :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< lmax i j > t ≈ t' : Sigma i j A B →
    l = j →
    Γ ⊢< lsucc j > T ≡ B <[ (pi1 i j A B t) .. ] : Sort j →
    ai_inv_data Γ l (pi2 i j A B t) (pi2 i j A' B' t') T
| aiinv_unit k T :
    ⊢ Γ →
    l = lsucc k →
    Γ ⊢< lsucc (lsucc k) > T ≡ Sort k : Sort (lsucc k) →
    ai_inv_data Γ l (Unit k) (Unit k) T
| aiinv_star k T :
    ⊢ Γ →
    l = k →
    Γ ⊢< lsucc k > T ≡ Unit k : Sort k →
    ai_inv_data Γ l (star k) (star k) T
| aiinv_nat T :
    ⊢ Γ →
    l = lsucc lzero →
    Γ ⊢< lsucc (lsucc lzero) > T ≡ Sort lzero : Sort (lsucc lzero) →
    ai_inv_data Γ l Nat Nat T
| aiinv_zero T :
    ⊢ Γ →
    l = lzero →
    Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero →
    ai_inv_data Γ l zero zero T
| aiinv_succ t t' T :
    Γ ⊢< lzero > t ≈ t' : Nat →
    l = lzero →
    Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero →
    ai_inv_data Γ l (succ t) (succ t') T
| aiinv_rec k P t a b P' t' a' b' T :
    Γ ,, (lzero , Nat) ⊢< lsucc k > P ≈ P' : Sort k →
    Γ ⊢< lzero > t ≈ t' : Nat →
    Γ ⊢< k > a ≈ a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (k , P) ⊢< k > b ≈ b' : P <[ psucc ] →
    l = k →
    Γ ⊢< lsucc k > T ≡ P <[ t .. ] : Sort k →
    ai_inv_data Γ l (rec k P t a b) (rec k P' t' a' b') T.

Lemma annirr_inv Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  ai_inv_data Γ l t u T.
Proof.
  intros h.
  assert (hT : Γ ⊢< lsucc l > T : Sort l).
  { eapply validity_ty_ty. eapply annirr_typing_l. eassumption. }
  induction h.
  all: try solve [ econstructor ; eauto using conv_refl ].
  assert (hA : Γ ⊢< lsucc l > A : Sort l) by eauto using validity_conv_left.
  specialize (IHh hA).
  inversion IHh ; subst ; econstructor ; eauto using conv_sym, conv_trans.
Qed.

Lemma annirr_conv_ty Γ l t u A B :
  Γ ⊢< l > t ≈ u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t ≈ u : B.
Proof.
  intros. eapply ai_conv. all: eassumption.
Qed.

Lemma annirr_conv_ty_sym Γ l t u A B :
  Γ ⊢< l > t ≈ u : A →
  Γ ⊢< lsucc l > B ≡ A : Sort l →
  Γ ⊢< l > t ≈ u : B.
Proof.
  intros. eapply ai_conv. 1: eassumption. apply conv_sym. assumption.
Qed.

(** ** Symmetry and transitivity (Lemma 3.5) *)

(** Lemma 3.5(1) *)
Lemma annirr_sym Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  Γ ⊢< l > u ≈ t : T.
Proof.
  induction 1 ; ai_typing.
  all: try solve [ econstructor ; eauto ].
  - (* Π *)
    econstructor. 1: assumption.
    eapply annirr_conv_ty_in_ctx. 1: eassumption. apply annirr_conv. assumption.
  - (* λ *)
    eapply annirr_conv_ty_sym. 2: apply conv_pi' ; eassumption.
    econstructor.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + eapply annirr_conv_ty_in_ctx. 2: eassumption.
      eapply annirr_conv_ty. all: eassumption.
  - (* application *)
    assert (hu : Γ ⊢< i > u' ≡ u : A) by (apply conv_sym ; apply annirr_conv ; assumption).
    eapply annirr_conv_ty.
    1: econstructor.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + eapply annirr_conv_ty. 1: eassumption. apply conv_pi' ; assumption.
    + eapply annirr_conv_ty. all: eassumption.
    + eapply conv_subst1. 2: exact hu. apply conv_sym. assumption.
  - (* Σ *)
    econstructor. 1: assumption.
    eapply annirr_conv_ty_in_ctx. 1: eassumption. apply annirr_conv. assumption.
  - (* pair *)
    assert (ha : Γ ⊢< i > a ≡ a' : A) by (apply annirr_conv ; assumption).
    eapply annirr_conv_ty_sym. 2: apply conv_sigma' ; eassumption.
    econstructor.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + eapply annirr_conv_ty. all: eassumption.
    + eapply annirr_conv_ty. 1: eassumption. eapply conv_subst1. all: eassumption.
  - (* first projection *)
    eapply annirr_conv_ty_sym. 2: eassumption.
    econstructor.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + eapply annirr_conv_ty. 1: eassumption. apply conv_sigma' ; assumption.
  - (* second projection *)
    assert (hp : Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A' B' t' : A).
    { apply annirr_conv. econstructor. all: eassumption. }
    eapply annirr_conv_ty.
    1: econstructor.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + eapply annirr_conv_ty. 1: eassumption. apply conv_sigma' ; assumption.
    + eapply conv_subst1. 2: (apply conv_sym ; exact hp). apply conv_sym. assumption.
  - (* recursor *)
    assert (hP : Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l) by (apply annirr_conv ; assumption).
    assert (ht : Γ ⊢< lzero > t ≡ t' : Nat) by (apply annirr_conv ; assumption).
    eapply annirr_conv_ty.
    1: econstructor.
    + assumption.
    + assumption.
    + eapply annirr_conv_ty. 1: eassumption.
      eapply conv_subst1. 1: eassumption. apply conv_refl. constructor.
      eauto using validity_ty_ctx.
    + eapply annirr_conv_ty_in_ctx. 2: eassumption.
      eapply annirr_conv_ty. 1: eassumption.
      apply conv_psucc. assumption.
    + eapply conv_subst1. 1: apply conv_sym ; eassumption. apply conv_sym. assumption.
Qed.

(** Inversion lemmas for each constructor. *)

Lemma ai_pi_inv Γ l i j A B v T :
  Γ ⊢< l > Pi i j A B ≈ v : T →
  ∃ A' B', v = Pi i j A' B' ∧
    Γ ⊢< lsucc i > A ≈ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≈ B' : Sort j ∧
    l = lsucc (lmax i j) ∧
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)).
Proof.
  intros h. apply annirr_inv in h. inversion h. subst. eauto 10.
Qed.

Lemma ai_sigma_inv Γ l i j A B v T :
  Γ ⊢< l > Sigma i j A B ≈ v : T →
  ∃ A' B', v = Sigma i j A' B' ∧
    Γ ⊢< lsucc i > A ≈ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≈ B' : Sort j ∧
    l = lsucc (lmax i j) ∧
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)).
Proof.
  intros h. apply annirr_inv in h. inversion h. subst. eauto 10.
Qed.

Lemma ai_lam_inv Γ l i j A B t v T :
  Γ ⊢< l > lam i j A B t ≈ v : T →
  ∃ A' B' t', v = lam i j A' B' t' ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
    Γ ,, (i , A) ⊢< j > t ≈ t' : B ∧
    l = lmax i j ∧
    Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j).
Proof.
  intros h. apply annirr_inv in h. inversion h. subst. eauto 10.
Qed.

Lemma ai_app_inv Γ l i j A B t u v T :
  Γ ⊢< l > app i j A B t u ≈ v : T →
  ∃ A' B' t' u', v = app i j A' B' t' u' ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
    Γ ⊢< lmax i j > t ≈ t' : Pi i j A B ∧
    Γ ⊢< i > u ≈ u' : A ∧
    l = j ∧
    Γ ⊢< lsucc j > T ≡ B <[ u .. ] : Sort j.
Proof.
  intros h. apply annirr_inv in h. inversion h. subst. eauto 15.
Qed.

Lemma ai_pair_inv Γ l i j A B a b v T :
  Γ ⊢< l > pair i j A B a b ≈ v : T →
  ∃ A' B' a' b', v = pair i j A' B' a' b' ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
    Γ ⊢< i > a ≈ a' : A ∧
    Γ ⊢< j > b ≈ b' : B <[ a .. ] ∧
    l = lmax i j ∧
    Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j).
Proof.
  intros h. apply annirr_inv in h. inversion h. subst. eauto 15.
Qed.

Lemma ai_pi1_inv Γ l i j A B t v T :
  Γ ⊢< l > pi1 i j A B t ≈ v : T →
  ∃ A' B' t', v = pi1 i j A' B' t' ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
    Γ ⊢< lmax i j > t ≈ t' : Sigma i j A B ∧
    l = i ∧
    Γ ⊢< lsucc i > T ≡ A : Sort i.
Proof.
  intros h. apply annirr_inv in h. inversion h. subst. eauto 10.
Qed.

Lemma ai_pi2_inv Γ l i j A B t v T :
  Γ ⊢< l > pi2 i j A B t ≈ v : T →
  ∃ A' B' t', v = pi2 i j A' B' t' ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
    Γ ⊢< lmax i j > t ≈ t' : Sigma i j A B ∧
    l = j ∧
    Γ ⊢< lsucc j > T ≡ B <[ (pi1 i j A B t) .. ] : Sort j.
Proof.
  intros h. apply annirr_inv in h. inversion h. subst. eauto 10.
Qed.

Lemma ai_succ_inv Γ l t v T :
  Γ ⊢< l > succ t ≈ v : T →
  ∃ t', v = succ t' ∧
    Γ ⊢< lzero > t ≈ t' : Nat ∧
    l = lzero ∧
    Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero.
Proof.
  intros h. apply annirr_inv in h. inversion h. subst. eauto 10.
Qed.

Lemma ai_rec_inv Γ l k P t a b v T :
  Γ ⊢< l > rec k P t a b ≈ v : T →
  ∃ P' t' a' b', v = rec k P' t' a' b' ∧
    Γ ,, (lzero , Nat) ⊢< lsucc k > P ≈ P' : Sort k ∧
    Γ ⊢< lzero > t ≈ t' : Nat ∧
    Γ ⊢< k > a ≈ a' : P <[ zero .. ] ∧
    Γ ,, (lzero , Nat) ,, (k , P) ⊢< k > b ≈ b' : P <[ psucc ] ∧
    l = k ∧
    Γ ⊢< lsucc k > T ≡ P <[ t .. ] : Sort k.
Proof.
  intros h. apply annirr_inv in h. inversion h. subst. eauto 15.
Qed.

Lemma ai_var_inv Γ l x v T :
  Γ ⊢< l > var x ≈ v : T →
  v = var x.
Proof.
  intros h. apply annirr_inv in h. inversion h. reflexivity.
Qed.

Lemma ai_atom_inv Γ l t v T :
  Γ ⊢< l > t ≈ v : T →
  match t with
  | Sort _ | Unit _ | star _ | Nat | zero => v = t
  | _ => True
  end.
Proof.
  intros h. apply annirr_inv in h. inversion h. all: reflexivity.
Qed.

(** Lemma 3.5(2) *)
Lemma annirr_trans Γ l t u v T :
  Γ ⊢< l > t ≈ u : T →
  Γ ⊢< l > u ≈ v : T →
  Γ ⊢< l > t ≈ v : T.
Proof.
  intros h. induction h in v |- * ; intros h'.
  16:{ eapply annirr_conv_ty. 2: eassumption. eapply IHh.
       eapply annirr_conv_ty_sym. all: eassumption. }
  all: ai_typing.
  all: try assumption.
  - (* Π *)
    destruct (ai_pi_inv _ _ _ _ _ _ _ _ h') as (A'' & B'' & -> & hA & hB & _ & _).
    econstructor. 1: eauto.
    eapply IHh2. eapply annirr_conv_ty_in_ctx. 1: eassumption.
    apply conv_sym. apply annirr_conv. assumption.
  - (* λ *)
    destruct (ai_lam_inv _ _ _ _ _ _ _ _ _ h') as (A'' & B'' & t'' & -> & hA & hB & ht & _ & hT).
    econstructor.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply IHh. eapply annirr_conv_ty_in_ctx. 2: (apply conv_sym ; eassumption).
      eapply annirr_conv_ty_sym. 1: eassumption.
      eapply conv_conv_ext. all: eassumption.
  - (* application *)
    destruct (ai_app_inv _ _ _ _ _ _ _ _ _ _ h') as (A'' & B'' & t'' & u'' & -> & hA & hB & ht & hu & _ & hT).
    econstructor.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply IHh1. eapply annirr_conv_ty_sym. 1: eassumption. apply conv_pi' ; assumption.
    + eapply IHh2. eapply annirr_conv_ty_sym. all: eassumption.
  - (* Σ *)
    destruct (ai_sigma_inv _ _ _ _ _ _ _ _ h') as (A'' & B'' & -> & hA & hB & _ & _).
    econstructor. 1: eauto.
    eapply IHh2. eapply annirr_conv_ty_in_ctx. 1: eassumption.
    apply conv_sym. apply annirr_conv. assumption.
  - (* pair *)
    destruct (ai_pair_inv _ _ _ _ _ _ _ _ _ _ h') as (A'' & B'' & a'' & b'' & -> & hA & hB & ha & hb & _ & hT).
    econstructor.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply IHh1. eapply annirr_conv_ty_sym. all: eassumption.
    + eapply IHh2. eapply annirr_conv_ty_sym. 1: eassumption.
      eapply conv_subst1. 1: eassumption. apply annirr_conv. assumption.
  - (* first projection *)
    destruct (ai_pi1_inv _ _ _ _ _ _ _ _ _ h') as (A'' & B'' & t'' & -> & hA & hB & ht & _ & hT).
    econstructor.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply IHh. eapply annirr_conv_ty_sym. 1: eassumption. apply conv_sigma' ; assumption.
  - (* second projection *)
    destruct (ai_pi2_inv _ _ _ _ _ _ _ _ _ h') as (A'' & B'' & t'' & -> & hA & hB & ht & _ & hT).
    econstructor.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply IHh. eapply annirr_conv_ty_sym. 1: eassumption. apply conv_sigma' ; assumption.
  - (* successor *)
    destruct (ai_succ_inv _ _ _ _ _ h') as (t'' & -> & ht & _ & _).
    econstructor. eauto.
  - (* recursor *)
    destruct (ai_rec_inv _ _ _ _ _ _ _ _ _ h') as (P'' & t'' & a'' & b'' & -> & hP & ht & ha & hb & _ & hT).
    assert (hPP : Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l) by (apply annirr_conv ; assumption).
    econstructor.
    + eauto.
    + eauto.
    + eapply IHh3. eapply annirr_conv_ty_sym. 1: eassumption.
      eapply conv_subst1. 1: eassumption. apply conv_refl. constructor.
      eauto using validity_ty_ctx.
    + eapply IHh4. eapply annirr_conv_ty_in_ctx. 2: (apply conv_sym ; eassumption).
      eapply annirr_conv_ty_sym. 1: eassumption.
      eapply conv_conv_ext. 2: eassumption. apply conv_psucc. assumption.
Qed.

(** ** Annotation irrelevance preserves long normal forms (Lemma 3.7) *)

Lemma annirr_nf_ne :
  (∀ Γ l v T, Γ ⊢nf< l > v : T → ∀ v', Γ ⊢< l > v ≈ v' : T → Γ ⊢nf< l > v' : T) ∧
  (∀ Γ l n T, Γ ⊢ne< l > n : T → ∀ n', Γ ⊢< l > n ≈ n' : T → Γ ⊢ne< l > n' : T).
Proof.
  apply nf_mutind.
  all: intros.
  all: try solve [ apply ai_atom_inv in H ; subst ; econstructor ; assumption ].
  all: try solve [ apply ai_atom_inv in H0 ; subst ; econstructor ; assumption ].
  - (* Π *)
    destruct (ai_pi_inv _ _ _ _ _ _ _ _ H1) as (A' & B' & -> & hA & hB & _ & _).
    constructor. 1: eauto.
    eapply nf_conv_ctx. 1: eauto.
    apply ctx_conv_ext. apply annirr_conv. assumption.
  - (* Σ *)
    destruct (ai_sigma_inv _ _ _ _ _ _ _ _ H1) as (A' & B' & -> & hA & hB & _ & _).
    constructor. 1: eauto.
    eapply nf_conv_ctx. 1: eauto.
    apply ctx_conv_ext. apply annirr_conv. assumption.
  - (* successor *)
    destruct (ai_succ_inv _ _ _ _ _ H0) as (v'' & -> & hv & _ & _).
    constructor. eauto.
  - (* λ *)
    destruct (ai_lam_inv _ _ _ _ _ _ _ _ _ H0) as (A' & B' & v'' & -> & hA & hB & hv & _ & _).
    eapply nf_conv. 2: (apply conv_sym ; apply conv_pi' ; eassumption).
    constructor.
    + eauto using validity_conv_right.
    + eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
    + eapply nf_conv_ctx. 2: (apply ctx_conv_ext ; eassumption).
      eapply nf_conv. 2: eassumption. eauto.
  - (* pair *)
    destruct (ai_pair_inv _ _ _ _ _ _ _ _ _ _ H1) as (A' & B' & a' & b' & -> & hA & hB & ha & hb & _ & _).
    eapply nf_conv. 2: (apply conv_sym ; apply conv_sigma' ; eassumption).
    constructor.
    + eauto using validity_conv_right.
    + eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
    + eapply nf_conv. 2: eassumption. eauto.
    + eapply nf_conv. 1: eauto.
      eapply conv_subst1. 1: eassumption. apply annirr_conv. assumption.
  - (* neutral *)
    econstructor. all: eauto.
  - (* conversion *)
    eapply nf_conv. 2: eassumption.
    eapply H. eapply annirr_conv_ty_sym. all: eassumption.
  - (* variable *)
    rewrite (ai_var_inv _ _ _ _ _ H). constructor. all: assumption.
  - (* application *)
    destruct (ai_app_inv _ _ _ _ _ _ _ _ _ _ H1) as (A' & B' & n2 & v2 & -> & hA & hB & hn & hv & _ & _).
    eapply ne_conv. 1: econstructor.
    + eauto using validity_conv_right.
    + eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
    + eapply ne_conv. 1: eauto. apply conv_pi' ; assumption.
    + eapply nf_conv. 1: eauto. assumption.
    + apply conv_sym. eapply conv_subst1. 1: eassumption. apply annirr_conv. assumption.
  - (* first projection *)
    destruct (ai_pi1_inv _ _ _ _ _ _ _ _ _ H0) as (A' & B' & n2 & -> & hA & hB & hn & _ & _).
    eapply ne_conv. 1: econstructor.
    + eauto using validity_conv_right.
    + eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
    + eapply ne_conv. 1: eauto. apply conv_sigma' ; assumption.
    + apply conv_sym. assumption.
  - (* second projection *)
    destruct (ai_pi2_inv _ _ _ _ _ _ _ _ _ H0) as (A' & B' & n2 & -> & hA & hB & hn & _ & _).
    assert (hp : Γ ⊢< i > pi1 i j A B n ≡ pi1 i j A' B' n2 : A).
    { apply annirr_conv. econstructor. all: eassumption. }
    eapply ne_conv. 1: econstructor.
    + eauto using validity_conv_right.
    + eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
    + eapply ne_conv. 1: eauto. apply conv_sigma' ; assumption.
    + apply conv_sym. eapply conv_subst1. all: eassumption.
  - (* recursor *)
    destruct (ai_rec_inv _ _ _ _ _ _ _ _ _ H3) as (P' & nn & a' & b' & -> & hP & hn & ha & hb & _ & _).
    assert (hPP : Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l) by (apply annirr_conv ; assumption).
    eapply ne_conv. 1: econstructor.
    + eauto.
    + eauto.
    + eapply nf_conv. 1: eauto.
      eapply conv_subst1. 1: eassumption. apply conv_refl. constructor.
      eauto using validity_ty_ctx, annirr_typing_l.
    + eapply nf_conv_ctx. 2: (apply ctx_conv_ext ; eassumption).
      eapply nf_conv. 1: eauto. apply conv_psucc. assumption.
    + apply conv_sym. eapply conv_subst1. 1: eassumption. apply annirr_conv. assumption.
  - (* conversion *)
    eapply ne_conv. 2: eassumption.
    eapply H. eapply annirr_conv_ty_sym. all: eassumption.
Qed.

(** Lemma 3.7 *)
Lemma annirr_nf Γ l v v' T :
  Γ ⊢nf< l > v : T →
  Γ ⊢< l > v ≈ v' : T →
  Γ ⊢nf< l > v' : T.
Proof.
  intros. eapply annirr_nf_ne. all: eassumption.
Qed.

Lemma annirr_ne Γ l n n' T :
  Γ ⊢ne< l > n : T →
  Γ ⊢< l > n ≈ n' : T →
  Γ ⊢ne< l > n' : T.
Proof.
  intros. eapply annirr_nf_ne. all: eassumption.
Qed.

(** ** Compatibility with expansions (Lemma 4.5) *)

Lemma ren_up_conv Γ i A j B B' :
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ,, (i , A) ,, (i , S ⋅ A) ⊢< lsucc j > up_ren S ⋅ B ≡ up_ren S ⋅ B' : Sort j.
Proof.
  intros h.
  assert (hA : Γ ⊢< lsucc i > A : Sort i).
  { eapply validity_conv_ctx in h. inversion h. assumption. }
  eapply conv_ren. 1: eassumption.
  - econstructor. 1: eauto using validity_conv_ctx.
    eapply ty_weak in hA. 2: exact hA. exact hA.
  - eapply WellRen_up. 2: reflexivity. apply WellRen_S.
  - reflexivity.
Qed.

Lemma annirr_eta_gen Γ l t u T h h' :
  is_neg_canonical h →
  Γ ⊢< l > t ≈ u : T →
  Γ ⊢ T ▹ h →
  canonical_conv Γ h h' →
  Γ ⊢< l > eta_exp h t ≈ eta_exp h' u : T.
Proof.
  intros hh htu hTh hc.
  pose proof (neg_form_inv _ _ _ hTh) as hcomp.
  destruct (eta_typing _ _ _ _ _ (annirr_typing_l _ _ _ _ _ htu) hTh) as (-> & _ & _).
  destruct hTh as [_ hT].
  eapply annirr_conv_ty_sym. 2: eassumption.
  eapply annirr_conv_ty in htu. 2: eassumption.
  destruct hc as [i j A B A' B' hA hB | i j A B A' B' hA hB | k | k | ].
  all: inversion hh ; subst.
  - cbn in *. destruct hcomp as [hAty hBty].
    assert (hΓA : ⊢ Γ ,, (i , A)) by eauto using ctx_cons, validity_ty_ctx.
    econstructor. 1,2: assumption.
    eapply meta_conv_ai. 1: econstructor.
    + exact (conv_weak _ _ _ _ (Sort i) _ _ hA hAty).
    + apply ren_up_conv. assumption.
    + eapply annirr_weak in htu. 2: exact hAty. exact htu.
    + econstructor. 1: eauto using ctx_cons, ty_weak.
      constructor.
    + rasimpl. apply subst_var0_shift.
  - cbn in *. destruct hcomp as [hAty hBty].
    assert (hp : Γ ⊢< i > pi1 i j A B t ≈ pi1 i j A' B' u : A) by (econstructor ; eassumption).
    econstructor. 1,2: assumption.
    + assumption.
    + eapply annirr_conv_ty. 1: (econstructor ; eassumption).
      apply conv_refl. eapply ty_subst1. 1: eassumption.
      eapply annirr_typing_l. eassumption.
  - apply annirr_refl. constructor. eauto using annirr_ctx.
Qed.

(** Lemma 4.5(1) *)
Lemma annirr_eta Γ l t u T h :
  Γ ⊢< l > t ≈ u : T →
  Γ ⊢ T ▹ h →
  Γ ⊢< l > eta_exp h t ≈ eta_exp h u : T.
Proof.
  intros htu hTh.
  pose proof (neg_form_inv _ _ _ hTh) as hcomp.
  eapply annirr_eta_gen. 1: apply hTh. 1,2: eassumption.
  destruct hTh as [hh _]. destruct hh as [i j A B | i j A B | k].
  - destruct hcomp. constructor. all: apply conv_refl. all: assumption.
  - destruct hcomp. constructor. all: apply conv_refl. all: assumption.
  - constructor.
Qed.

(** Lemma 4.5(2) *)
Lemma annirr_eta_inj `{Injectivity} Γ l t u T h h' :
  Γ ⊢< l > t ≈ u : T →
  Γ ⊢ T ▹ h →
  Γ ⊢ T ▹ h' →
  Γ ⊢< l > eta_exp h t ≈ eta_exp h' u : T.
Proof.
  intros htu hTh hTh'.
  eapply annirr_eta_gen. 1: apply hTh. 1,2: eassumption.
  eapply neg_form_unique. all: eassumption.
Qed.

(** Iterated version of Lemma 4.5(1). *)
Lemma annirr_etas Γ l t u T H :
  Γ ⊢< l > t ≈ u : T →
  neg_forms Γ T H →
  Γ ⊢< l > etas H t ≈ etas H u : T.
Proof.
  intros htu hH. induction hH. 1: assumption.
  cbn. apply annirr_eta. all: assumption.
Qed.

End Make.
