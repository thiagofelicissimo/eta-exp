(** * Basic metatheory (Section 2.3, Proposition 2.4)

  Weakening, substitution, context conversion, validity, inversion and uniqueness of
  types. The proofs follow the ones of the typed-confluence project. *)

From Stdlib Require Import
  Utf8 List Arith Bool Lia Setoid Morphisms Relation_Definitions.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require Typing.

Module Make (Import L : Levels).

Include Typing.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Preliminaries *)

Theorem refl_subst Γ σ Δ :
  Γ ⊢s σ : Δ →
  Γ ⊢s σ ≡ σ : Δ.
Proof.
  induction 1.
  - constructor.
  - constructor.
    + eauto.
    + apply conv_refl. assumption.
Qed.

Lemma varty_meta Γ l x A B :
  Γ ∋< l > x : A →
  A = B →
  Γ ∋< l > x : B.
Proof.
  intros h ->. exact h.
Qed.

Lemma WellRen_meta Γ Γ' Δ Δ' ρ :
  Γ ⊢r ρ : Δ →
  Γ = Γ' →
  Δ = Δ' →
  Γ' ⊢r ρ : Δ'.
Proof.
  intros ? -> ->. auto.
Qed.

#[export] Instance WellRen_morphism :
  Proper (eq ==> (`=1`) ==> eq ==> iff) WellRen.
Proof.
  intros Γ ? <- ρ ρ' e Δ ? <-.
  revert ρ ρ' e. wlog_iff. intros ρ ρ' e h.
  induction h as [| ρ Δ l A h ih ho] in ρ', e |- *.
  - constructor.
  - constructor.
    + eapply ih. intros x. unfold ">>". apply e.
    + rewrite <- e. assumption.
Qed.

Lemma autosubst_simpl_WellRen :
  ∀ Γ Δ r s,
    RenSimplification r s →
    Γ ⊢r r : Δ ↔ Γ ⊢r s : Δ.
Proof.
  intros Γ Δ r s H.
  apply WellRen_morphism. 1,3: auto.
  apply H.
Qed.

#[export] Hint Rewrite -> autosubst_simpl_WellRen : rasimpl_outermost.

Lemma WellRen_weak Γ Δ ρ l A :
  Γ ⊢r ρ : Δ →
  Γ ,, (l, A) ⊢r (ρ >> S) : Δ.
Proof.
  induction 1 as [| ρ Δ i B h ih ho] in l, A |- *.
  - constructor.
  - constructor.
    + auto.
    + eapply varty_meta.
      * unfold ">>". constructor. eassumption.
      * rasimpl. reflexivity.
Qed.

Lemma WellRen_up Γ Δ l A A' ρ :
  Γ ⊢r ρ : Δ →
  A' = ρ ⋅ A →
  Γ ,, (l, A') ⊢r up_ren ρ : Δ ,, (l, A).
Proof.
  intros h p. subst.
  constructor.
  - rasimpl. apply WellRen_weak. assumption.
  - rasimpl. cbn. eapply varty_meta.
    + constructor.
    + rasimpl. reflexivity.
Qed.

Lemma varty_ren Γ Δ ρ x l A :
  Γ ∋< l > x : A →
  Δ ⊢r ρ : Γ →
  Δ ∋< l > ρ x : ρ ⋅ A.
Proof.
  intros hx hr.
  induction hr as [| ρ Γ i B h ih ho] in x, l, A, hx |- *.
  1: inversion hx.
  inversion hx. all: subst.
  - rasimpl. assumption.
  - rasimpl. apply ih. assumption.
Qed.

Lemma WellRen_comp Γ Δ Θ ρ ρ' :
  Δ ⊢r ρ : Θ →
  Γ ⊢r ρ' : Δ →
  Γ ⊢r (ρ >> ρ') : Θ.
Proof.
  intros hρ hρ'.
  induction hρ as [| ρ Θ i B h ih ho] in ρ', Γ, hρ' |- *.
  - constructor.
  - constructor.
    + eauto.
    + unfold ">>". eapply varty_meta.
      1: eauto using varty_ren.
      rasimpl. reflexivity.
Qed.

Lemma WellRen_id Γ :
  Γ ⊢r id : Γ.
Proof.
  induction Γ as [| [l A] Γ ih].
  - constructor.
  - constructor.
    + change (S >> id) with (id >> S).
      eauto using WellRen_weak.
    + constructor.
Qed.

Lemma WellRen_S Γ l A :
  Γ ,, (l, A) ⊢r S : Γ.
Proof.
  change S with (id >> S).
  apply WellRen_weak.
  apply WellRen_id.
Qed.

Lemma meta_conv Γ t l A B :
  Γ ⊢< l > t : A →
  A = B →
  Γ ⊢< l > t : B.
Proof.
  intros ? ->. auto.
Qed.

Lemma meta_conv_conv Γ u v l A B :
  Γ ⊢< l > u ≡ v : A →
  A = B →
  Γ ⊢< l > u ≡ v : B.
Proof.
  intros ? ->. auto.
Qed.

Lemma meta_rhs_conv Γ u v w l A :
  Γ ⊢< l > u ≡ v : A →
  v = w →
  Γ ⊢< l > u ≡ w : A.
Proof.
  intros ? ->. auto.
Qed.

Lemma meta_lvl Γ t A i j :
  Γ ⊢< i > t : A →
  i = j →
  Γ ⊢< j > t : A.
Proof.
  intros ? ->. assumption.
Qed.

Scheme typing_mut := Induction for typing Sort Prop
with conversion_mut := Induction for conversion Sort Prop.
Combined Scheme typing_mutind from typing_mut, conversion_mut.

Lemma validity_ctx :
  (∀ Γ l t A,
    Γ ⊢< l > t : A →
    ⊢ Γ
  ) ∧
  (∀ Γ l u v A,
    Γ ⊢< l > u ≡ v : A →
    ⊢ Γ).
Proof.
  apply typing_mutind. all: eauto.
Qed.

Corollary validity_ty_ctx Γ l t A :
  Γ ⊢< l > t : A →
  ⊢ Γ.
Proof.
  intros h. eapply validity_ctx in h; eauto.
Qed.

Corollary validity_conv_ctx Γ l t u A :
  Γ ⊢< l > t ≡ u : A →
  ⊢ Γ.
Proof.
  intros h. eapply validity_ctx in h; eauto.
Qed.

Ltac meta_conv :=
  lazymatch goal with
  | |- _ ⊢< _ > _ : _ => eapply meta_conv
  | |- _ ⊢< _ > _ ≡ _ : _ => eapply meta_conv_conv
  end.

Lemma well_rcons_alt Γ Δ x ρ l A :
  Γ ⊢r ρ : Δ →
  Γ ∋< l > x : ρ ⋅ A →
  Γ ⊢r (x .: ρ) : Δ ,, (l , A).
Proof.
  intros hr hx.
  constructor.
  - erewrite autosubst_simpl_WellRen. 2: exact _.
    assumption.
  - cbn. rasimpl. assumption.
Qed.

Lemma varty0_eq Γ l A B :
  S ⋅ A = B →
  Γ ,, (l , A) ∋< l > 0 : B.
Proof.
  intros <-.
  constructor.
Qed.

Lemma vartyS_eq Γ i j A B C x :
  Γ ∋< i > x : A →
  S ⋅ A = C →
  Γ ,, (j, B) ∋< i > S x : C.
Proof.
  intros h <-.
  constructor. assumption.
Qed.

Create HintDb sidecond.

#[export] Hint Resolve
  WellRen_up WellRen_comp WellRen_S well_rcons_alt varty0_eq vartyS_eq
  ctx_nil ctx_cons
  : sidecond.

#[export] Hint Extern 100 (_ = _) =>
  rasimpl ; reflexivity : sidecond.

Ltac eqtac :=
  solve [ unfold psucc ; rasimpl ; reflexivity | unfold psucc ; asimpl ; reflexivity ].

(** Well-formedness of the contexts of the premises of a recursor. *)
Ltac rec_ctx tac :=
  match goal with
  | |- context [ rec ?l ?P' _ _ _ ] =>
    match goal with
    | h : ⊢ ?Δ |- _ =>
      assert (⊢ Δ ,, (lzero , Nat)) by eauto using ctx_cons, typing ;
      assert (Δ ,, (lzero , Nat) ⊢< lsucc l > P' : Sort l) by tac ;
      assert (⊢ Δ ,, (lzero , Nat) ,, (l, P')) by eauto using ctx_cons
    end
  end.

Ltac ren_side :=
  solve [ eauto using typing with sidecond
        | meta_conv ; [ eauto 6 using typing with sidecond | eqtac ] ].

(** ** Weakening (Proposition 2.4(1)), as stability under well-typed renamings *)

Lemma typing_conversion_ren :
  (∀ Γ l t A,
    Γ ⊢< l > t : A →
    ∀ Δ ρ,
      ⊢ Δ →
      Δ ⊢r ρ : Γ →
      Δ ⊢< l > ρ ⋅ t : ρ ⋅ A
  ) ∧
  (∀ Γ l u v A,
    Γ ⊢< l > u ≡ v : A →
    ∀ Δ ρ,
      ⊢ Δ →
      Δ ⊢r ρ : Γ →
      Δ ⊢< l > ρ ⋅ u ≡ ρ ⋅ v : ρ ⋅ A).
Proof.
  apply typing_mutind.
  all: try solve [ intros ; try econstructor ; eauto using varty_ren with sidecond ].
  all: intros; cbn in *.
  (* typing and congruence rules *)
  (* typing and congruence rules *)
  1-8: try solve [ meta_conv ; [ econstructor ; ren_side | eqtac ] ].
  (* recursors *)
  1-2: rec_ctx ren_side ; meta_conv ; [ econstructor ; ren_side | eqtac ].
  (* computation rules *)
  1-5: try rec_ctx ren_side ; eapply meta_conv_conv ; [
    eapply meta_rhs_conv ; [
      first [ eapply conv_beta | eapply conv_pi1pair | eapply conv_pi2pair
            | eapply conv_rec_zero | eapply conv_rec_succ ] ; ren_side
    | eqtac ]
  | eqtac ].
  (* η-rule for dependent functions *)
  eapply meta_rhs_conv.
  - eapply conv_eta_pi. all: ren_side.
  - eqtac.
Qed.

Lemma type_ren Γ l t A Δ ρ A' :
  Γ ⊢< l > t : A →
  ⊢ Δ →
  Δ ⊢r ρ : Γ →
  A' = ρ ⋅ A →
  Δ ⊢< l > ρ ⋅ t : A'.
Proof.
  intros. subst. eapply typing_conversion_ren in H; eauto.
Qed.

Lemma conv_ren Γ l t u A Δ ρ A' :
  Γ ⊢< l > t ≡ u : A →
  ⊢ Δ →
  Δ ⊢r ρ : Γ →
  A' = ρ ⋅ A →
  Δ ⊢< l > ρ ⋅ t ≡ ρ ⋅ u : A'.
Proof.
  intros. subst. eapply typing_conversion_ren in H; eauto.
Qed.

(** ** Substitution (Proposition 2.4(2)) *)

#[export] Instance WellSubst_morphism :
  Proper (eq ==> eq ==> (`=1`) ==> iff) WellSubst.
Proof.
  intros Γ ? <- Δ ? <- σ σ' e.
  revert σ σ' e. wlog_iff. intros σ σ' e h.
  induction h as [| σ Δ l A h ih ho] in σ', e |- *.
  - constructor.
  - constructor.
    + eapply ih. intros x. unfold ">>". apply e.
    + rewrite <- e. assumption.
Qed.

Lemma autosubst_simpl_WellSubst :
  ∀ Γ Δ r s,
    SubstSimplification r s →
    Γ ⊢s r : Δ ↔ Γ ⊢s s : Δ.
Proof.
  intros Γ Δ r s H.
  apply WellSubst_morphism. 1,2: auto.
  apply H.
Qed.

#[export] Hint Rewrite -> autosubst_simpl_WellSubst : rasimpl_outermost.

Lemma well_scons_alt Γ Δ σ u l A :
  Γ ⊢s σ : Δ →
  Γ ⊢< l > u : A <[ σ ] →
  Γ ⊢s (u .: σ) : Δ ,, (l, A).
Proof.
  intros hs hu.
  constructor.
  - erewrite autosubst_simpl_WellSubst. 2: exact _.
    assumption.
  - cbn. rasimpl. assumption.
Qed.

Lemma WellSubst_weak Γ Δ σ l A :
  Γ ⊢s σ : Δ →
  Γ ⊢< lsucc l > A : Sort l →
  Γ ,, (l, A) ⊢s (σ >> ren_term S) : Δ.
Proof.
  induction 1 as [| σ Δ i B h ih ho] in l, A |- *.
  - constructor.
  - constructor.
    + auto.
    + eapply meta_conv.
      * unfold ">>". eapply typing_conversion_ren. 1: eassumption.
        1: econstructor; eauto using validity_ty_ctx.
        eapply WellRen_S.
      * rasimpl. reflexivity.
Qed.

Lemma WellSubst_up Γ Δ l A A' σ :
  Γ ⊢s σ : Δ →
  A' = A <[ σ ] →
  Γ ⊢< lsucc l > A <[ σ ] : Sort l →
  Γ ,, (l, A') ⊢s up_term σ : Δ ,, (l, A).
Proof.
  intros. subst.
  constructor.
  - rasimpl. apply WellSubst_weak; assumption.
  - rasimpl. cbn. econstructor.
    1: econstructor; eauto using validity_ty_ctx.
    eapply varty_meta.
    + constructor.
    + rasimpl. reflexivity.
Qed.

Lemma varty_subst Γ Δ σ x l A :
  Γ ∋< l > x : A →
  Δ ⊢s σ : Γ →
  Δ ⊢< l > σ x : A <[ σ ].
Proof.
  intros hx hs.
  induction hs as [| σ Γ i B h ih ho] in x, l, A, hx |- *.
  1: inversion hx.
  inversion hx. all: subst.
  - rasimpl. assumption.
  - rasimpl. apply ih. assumption.
Qed.

Lemma WellSubst_meta Γ Γ' Δ Δ' σ :
  Γ ⊢s σ : Δ →
  Γ = Γ' →
  Δ = Δ' →
  Γ' ⊢s σ : Δ'.
Proof.
  intros ? -> ->. auto.
Qed.

#[export] Hint Resolve
  WellSubst_up WellSubst_weak well_scons_alt
  : sidecond.

Ltac subst_side :=
  solve [ eauto using typing, WellSubst_up with sidecond
        | meta_conv ; [ eauto 6 using typing, WellSubst_up with sidecond | eqtac ] ].

Lemma typing_conversion_subst :
  (∀ Γ l t A,
    Γ ⊢< l > t : A →
    ∀ Δ σ,
      ⊢ Δ →
      Δ ⊢s σ : Γ →
      Δ ⊢< l > t <[ σ ] : A <[ σ ]
  ) ∧
  (∀ Γ l u v A,
    Γ ⊢< l > u ≡ v : A →
    ∀ Δ σ,
      ⊢ Δ →
      Δ ⊢s σ : Γ →
      Δ ⊢< l > u <[ σ ] ≡ v <[ σ ] : A <[ σ ]).
Proof.
  apply typing_mutind.
  all: try solve [ intros ; cbn ; eauto using varty_subst ].
  all: try solve [ intros ; try econstructor ; eauto using WellSubst_up, ctx_cons ].
  all: intros; cbn in *.
  (* typing and congruence rules *)
  1-16: try solve [ meta_conv ; [ econstructor ; subst_side | eqtac ] ].
  (* recursors *)
  1-2: rec_ctx subst_side ; meta_conv ; [ econstructor ; subst_side | eqtac ].
  (* computation rules *)
  1-5: try rec_ctx subst_side ; eapply meta_conv_conv ; [
    eapply meta_rhs_conv ; [
      first [ eapply conv_beta | eapply conv_pi1pair | eapply conv_pi2pair
            | eapply conv_rec_zero | eapply conv_rec_succ ] ; subst_side
    | eqtac ]
  | eqtac ].
  (* η-rules *)
  - eapply meta_rhs_conv.
    + eapply conv_eta_pi. all: subst_side.
    + eqtac.
  - eapply conv_eta_sigma. all: subst_side.
Qed.

Theorem subst_ty Γ l t A Δ σ A' :
  ⊢ Δ →
  Δ ⊢s σ : Γ →
  Γ ⊢< l > t : A →
  A' = A <[ σ ] →
  Δ ⊢< l > t <[ σ ] : A'.
Proof.
  intros. subst. eapply typing_conversion_subst in H1; eauto.
Qed.

Theorem subst_id Γ :
  ⊢ Γ →
  Γ ⊢s var : Γ.
Proof.
  induction Γ as [| (l, A) Γ ih].
  - constructor.
  - intros h. inversion h. subst. constructor.
    + eapply WellSubst_weak with (A := A) in ih; eauto.
    + econstructor; eauto. rasimpl. constructor.
Qed.

Lemma subst_one Γ l A u :
  Γ ⊢< l > u : A →
  Γ ⊢s u .. : Γ ,, (l, A).
Proof.
  intros h.
  apply well_scons_alt.
  - apply subst_id; eauto using validity_ty_ctx.
  - rasimpl. assumption.
Qed.

Lemma WellSubst_conv Γ Δ Ξ σ :
  Γ ⊢s σ : Δ →
  ⊢ Δ ≡ Ξ →
  Γ ⊢s σ : Ξ.
Proof.
  intros hs hc.
  induction hs as [| σ Δ l A hs ih h ] in Ξ, hc |- *.
  - inversion hc. constructor.
  - inversion hc. subst.
    constructor.
    + eapply ih. assumption.
    + eapply type_conv.
      * eassumption.
      * eapply meta_conv_conv.
        { eapply typing_conversion_subst. all: eauto using validity_ty_ctx. }
        reflexivity.
Qed.

(** Weaker versions of context conversion, which assume [⊢ Δ]. The real ones, which
  drop this assumption, are shown after validity. *)

Lemma pre_conv_in_ctx_ty Γ Δ t l A :
  Γ ⊢< l > t : A →
  ⊢ Δ →
  ⊢ Δ ≡ Γ →
  Δ ⊢< l > t : A.
Proof.
  intros h h' hc.
  eapply typing_conversion_subst with (σ := var) in h.
  - rasimpl in h. eassumption.
  - assumption.
  - eapply WellSubst_conv. 2: eassumption.
    apply subst_id. assumption.
Qed.

Lemma pre_conv_in_ctx_conv Γ Δ u v l A :
  Γ ⊢< l > u ≡ v : A →
  ⊢ Δ →
  ⊢ Δ ≡ Γ →
  Δ ⊢< l > u ≡ v : A.
Proof.
  intros h h' hc.
  eapply typing_conversion_subst with (σ := var) in h.
  - rasimpl in h. eassumption.
  - assumption.
  - eapply WellSubst_conv. 2: eassumption.
    apply subst_id. assumption.
Qed.

Lemma valid_varty Γ x A l :
  ⊢ Γ →
  Γ ∋< l > x : A →
  Γ ⊢< lsucc l > A : Sort l.
Proof.
  intros hΓ h.
  induction hΓ as [| Γ i B hΓ ih hB] in x, l, A, h |- *.
  1: inversion h.
  inversion h.
  - subst.
    eapply meta_conv.
    + eapply typing_conversion_ren. 3: eapply WellRen_S.
      1: eassumption. econstructor; eauto.
    + reflexivity.
  - subst.
    eapply meta_conv.
    + eapply typing_conversion_ren.
      2: econstructor; eauto.
      2: eapply WellRen_S.
      eapply ih. eassumption.
    + reflexivity.
Qed.

Lemma ctx_conv_refl Γ :
  ⊢ Γ →
  ⊢ Γ ≡ Γ.
Proof.
  induction 1 as [| Γ l A h ih hA].
  - constructor.
  - constructor. 1: assumption.
    apply conv_refl. assumption.
Qed.

#[export] Instance ConvSubst_morphism :
  Proper (eq ==> eq ==> (`=1`) ==> (`=1`) ==> iff) ConvSubst.
Proof.
  intros Γ ? <- Δ ? <- σ σ' e θ θ' e'.
  revert σ σ' e θ θ' e'. wlog_iff. intros σ σ' e θ θ' e' h.
  induction h as [| σ θ Δ l A h ih ho] in σ', e, θ', e' |- *.
  - constructor.
  - constructor.
    + eapply ih; unfold ">>". all: intro ; eauto.
    + rewrite <- e, <- e'. assumption.
Qed.

Lemma autosubst_simpl_ConvSubst :
  ∀ Γ Δ s1 s2 s3 s4,
    SubstSimplification s1 s2 →
    SubstSimplification s3 s4 →
    Γ ⊢s s1 ≡ s3 : Δ ↔ Γ ⊢s s2 ≡ s4 : Δ.
Proof.
  intros ?????? h1 h2.
  apply ConvSubst_morphism. 1,2: eauto.
  - apply h1.
  - apply h2.
Qed.

#[export] Hint Rewrite -> autosubst_simpl_ConvSubst : rasimpl_outermost.

Lemma conv_scons_alt Γ Δ σ θ u v l A :
  Γ ⊢s σ ≡ θ : Δ →
  Γ ⊢< l > u ≡ v : A <[ σ ] →
  Γ ⊢s (u .: σ) ≡ (v .: θ) : Δ ,, (l, A).
Proof.
  intros hs hu.
  constructor.
  - erewrite autosubst_simpl_ConvSubst. 2,3: exact _.
    assumption.
  - cbn. rasimpl. assumption.
Qed.

Lemma ConvSubst_weak Γ Δ σ θ l A :
  Γ ⊢s σ ≡ θ : Δ →
  Γ ⊢< lsucc l > A : Sort l →
  Γ ,, (l, A) ⊢s (σ >> ren_term S) ≡ (θ >> ren_term S) : Δ.
Proof.
  induction 1 as [| σ θ Δ i B h ih ho] in l, A |- *.
  - constructor.
  - constructor.
    + auto.
    + eapply meta_conv_conv.
      * unfold ">>". eapply typing_conversion_ren. 1: eassumption.
        1: econstructor; eauto using validity_ty_ctx.
        eapply WellRen_S.
      * rasimpl. reflexivity.
Qed.

Lemma conv_substs_up Γ Δ σ σ' l A :
  Γ ⊢s σ ≡ σ' : Δ →
  Γ ⊢< lsucc l > A <[ σ ] : Sort l →
  Γ ,, (l, A <[ σ ]) ⊢s up_term σ ≡ up_term σ' : Δ ,, (l, A).
Proof.
  intros h h'.
  apply conv_scons_alt.
  - apply ConvSubst_weak; assumption.
  - apply conv_refl. constructor. 1: econstructor; eauto using validity_ty_ctx.
    eapply varty_meta.
    + constructor.
    + rasimpl. reflexivity.
Qed.

Theorem substs_id Γ :
  ⊢ Γ →
  Γ ⊢s var ≡ var : Γ.
Proof.
  intros h.
  induction Γ as [| (l, A) Γ ih].
  - constructor.
  - inversion h. subst. constructor.
    + eapply ConvSubst_weak with (A := A) in ih.
      all: eassumption.
    + apply conv_refl. constructor. 1: eauto. rasimpl. constructor.
Qed.

Lemma substs_one Γ l A u v :
  Γ ⊢< l > u ≡ v : A →
  Γ ⊢s u .. ≡ v .. : Γ ,, (l, A).
Proof.
  intros h.
  apply conv_scons_alt.
  - apply substs_id. eauto using validity_conv_ctx.
  - rasimpl. assumption.
Qed.

Lemma varty_conv_substs Γ Δ σ θ x l A :
  Γ ∋< l > x : A →
  Δ ⊢s σ ≡ θ : Γ →
  Δ ⊢< l > σ x ≡ θ x : A <[ σ ].
Proof.
  intros hx hs.
  induction hs as [| σ θ Γ i B h ih ho] in x, l, A, hx |- *.
  1: inversion hx.
  inversion hx. all: subst.
  - rasimpl. assumption.
  - rasimpl. apply ih. assumption.
Qed.

#[export] Hint Resolve conv_substs_up : sidecond.

Ltac substs_side :=
  solve [ eauto using typing, conversion, WellSubst_up, conv_substs_up, subst_ty with sidecond
        | meta_conv ; [ eauto 6 using typing, conversion, WellSubst_up, conv_substs_up, subst_ty with sidecond | eqtac ] ].

Lemma WellSubst_up_nat Γ Δ σ :
  ⊢ Γ →
  Γ ⊢s σ : Δ →
  Γ ,, (lzero , Nat) ⊢s up_term σ : Δ ,, (lzero , Nat).
Proof.
  intros. eapply WellSubst_up. 1: eassumption. 1: reflexivity.
  cbn. eauto using typing.
Qed.

Lemma conv_substs_up_nat Γ Δ σ σ' :
  ⊢ Γ →
  Γ ⊢s σ ≡ σ' : Δ →
  Γ ,, (lzero , Nat) ⊢s up_term σ ≡ up_term σ' : Δ ,, (lzero , Nat).
Proof.
  intros. change Nat with (Nat <[ σ ]) at 1.
  eapply conv_substs_up. 1: eassumption.
  cbn. eauto using typing.
Qed.

(** Adds the substitutions of the typing hypotheses in the domain context. *)
Ltac subst_hyps :=
  repeat match goal with
  | H : ?Γ ⊢< ?l > ?t : ?A, hs : ?Δ ⊢s ?σ : ?Γ, hΔ : ⊢ ?Δ |- _ =>
    lazymatch goal with
    | _ : Δ ⊢< l > t <[ σ ] : _ |- _ => fail
    | _ =>
      let H' := fresh "Hs" in
      assert (H' : Δ ⊢< l > t <[ σ ] : A <[ σ ]) by (eapply subst_ty ; eauto) ;
      cbn in H'
    end
  end.

Lemma conv_substs Γ Δ σ σ' t l A :
  ⊢ Δ →
  Δ ⊢s σ ≡ σ' : Γ →
  Δ ⊢s σ : Γ →
  Γ ⊢< l > t : A →
  Δ ⊢< l > t <[ σ ] ≡ t <[ σ' ] : A <[ σ ].
Proof.
  intros h hs hst ht.
  induction ht in Δ, σ, σ', h, hs, hst |- *; cbn.
  1: eauto using varty_conv_substs.
  all: try solve [ apply conv_refl ; econstructor ; eauto ].
  all: subst_hyps.
  all: try solve [ meta_conv ; [ econstructor ; substs_side | eqtac ] ].
  (* recursors *)
  - assert (⊢ Δ ,, (lzero , Nat)) by eauto using ctx_cons, typing.
    assert (Δ ,, (lzero , Nat) ⊢< lsucc l > P <[ up_term σ ] : Sort l).
    { eapply subst_ty. 3: eassumption. all: eauto using typing with sidecond. }
    assert (⊢ Δ ,, (lzero , Nat) ,, (l, P <[ up_term σ ])) by eauto using ctx_cons.
    meta_conv.
    1: eapply conv_rec.
    + assumption.
    + eapply IHht1.
      * assumption.
      * apply conv_substs_up_nat; assumption.
      * apply WellSubst_up_nat; assumption.
    + eapply IHht2. all: eauto.
    + meta_conv. 1: eapply IHht3. all: eauto. eqtac.
    + meta_conv. 1: eapply IHht4. 4: eqtac.
      * assumption.
      * eapply conv_substs_up. 2: eassumption.
        apply conv_substs_up_nat; assumption.
      * eapply WellSubst_up. 2: reflexivity. 2: eassumption.
        apply WellSubst_up_nat; assumption.
    + eqtac.
  (* conversion rule *)
  - eapply conv_conv.
    + eapply IHht. all: eauto.
    + meta_conv. 1: eapply typing_conversion_subst. all: eauto.
Qed.
Theorem pre_subst_conv Γ l t u A Δ σ τ A' :
  ⊢ Δ →
  Δ ⊢s σ : Γ →
  Δ ⊢s σ ≡ τ : Γ →
  Γ ⊢< l > t : A →
  Γ ⊢< l > u : A →
  Γ ⊢< l > t ≡ u : A →
  A' = A <[ σ ] →
  Δ ⊢< l > t <[ σ ] ≡ u <[ τ ] : A'.
Proof.
  intros. subst.
  eapply conv_trans.
  1: eapply typing_conversion_subst in H4; eauto.
  eapply conv_substs; eauto.
Qed.

Lemma pre_conv_ty_in_ctx_ty Γ l A A' l' t B :
  Γ ,, (l , A) ⊢< l' > t : B →
  Γ ⊢< lsucc l > A' : Sort l →
  Γ ⊢< lsucc l > A ≡ A' : Sort l →
  Γ ,, (l , A') ⊢< l' > t : B.
Proof.
  intros ht hA' hAA'.
  eapply pre_conv_in_ctx_ty; eauto using ctx_typing, validity_ty_ctx.
  apply conv_ccons; eauto using ctx_conv_refl, validity_ty_ctx, conv_sym.
Qed.

Lemma pre_conv_ty_in_ctx_conv Γ l A A' l' t t' B :
  Γ ,, (l , A) ⊢< l' > t ≡ t' : B →
  Γ ⊢< lsucc l > A' : Sort l →
  Γ ⊢< lsucc l > A ≡ A' : Sort l →
  Γ ,, (l , A') ⊢< l' > t ≡ t' : B.
Proof.
  intros ht hA' hAA'.
  eapply pre_conv_in_ctx_conv; eauto using ctx_typing, validity_ty_ctx.
  apply conv_ccons; eauto using ctx_conv_refl, validity_ty_ctx, conv_sym.
Qed.

#[export] Hint Resolve validity_ty_ctx : sidecond.

Lemma subst_var0_shift B :
  B <[ var 0 .: S >> var ] = B.
Proof.
  rewrite <- (instId'_term B) at 2. apply ext_term. intros []. all: reflexivity.
Qed.

(** The substitution [psucc] of the step case of the recursor is well typed. *)
Lemma subst_psucc Γ l P :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
  Γ ,, (lzero , Nat) ,, (l, P) ⊢s psucc : Γ ,, (lzero , Nat).
Proof.
  intros h.
  assert (hN : ⊢ Γ ,, (lzero , Nat)) by eauto using validity_ty_ctx.
  assert (hNP : ⊢ Γ ,, (lzero , Nat) ,, (l, P)) by eauto using ctx_cons.
  inversion hN. subst.
  unfold psucc. apply well_scons.
  - change (↑ >> (succ (var 1) .: ↑ >> (↑ >> var))) with ((var >> ren_term ↑) >> ren_term ↑).
    eapply WellSubst_weak. 2: eassumption.
    eapply WellSubst_weak. 2: eassumption.
    apply subst_id. assumption.
  - cbn. apply type_succ. eapply type_var. 1: assumption.
    eapply vartyS_eq. 1: constructor. reflexivity.
Qed.

(** ** Validity (Proposition 2.4(4)) *)

Ltac validitysplit :=
  intros ; split ; [
    eapply meta_conv ; [ eapply meta_lvl ; [ econstructor | idtac ] | idtac ] |
    eapply type_conv ; [ eapply meta_lvl ; [ econstructor | idtac ] | idtac ]
  ].

Lemma validity_gen :
  (∀ Γ l t A,
    Γ ⊢< l > t : A →
    Γ ⊢< lsucc l > A : Sort l
  ) ∧
  (∀ Γ l u v A,
    Γ ⊢< l > u ≡ v : A →
    Γ ⊢< l > u : A ∧ Γ ⊢< l > v : A).
Proof.
  apply typing_mutind.
  all: try solve [ intuition eauto 5 using conversion, typing, validity_ty_ctx, valid_varty, meta_lvl, pre_conv_ty_in_ctx_ty, subst_ty, subst_one ].
  (* conv_lam *)
  - intros Γ i j A B t A' B' t' hA _ hAA' [_ hA'] hBB' [hB hB'] htt' [ht ht'].
    split. 1: eauto using typing.
    eapply type_conv.
    + eapply type_lam. 1: eassumption.
      * eapply pre_conv_ty_in_ctx_ty. all: eassumption.
      * eapply pre_conv_ty_in_ctx_ty. 2,3: eassumption.
        eapply type_conv. all: eassumption.
    + apply conv_sym. eapply conv_pi. all: eassumption.
  (* conv_app *)
  - intros Γ i j A B t u A' B' t' u' hA _ hAA' [_ hA'] hBB' [hB hB'] htt' [ht ht'] huu' [hu hu'].
    split. 1: eauto using typing.
    eapply type_conv.
    + eapply type_app. 1: eassumption.
      * eapply pre_conv_ty_in_ctx_ty. all: eassumption.
      * eapply type_conv. 1: eassumption. eapply conv_pi. all: eassumption.
      * eapply type_conv. all: eassumption.
    + apply conv_sym. eapply pre_subst_conv.
      all: eauto using validity_ty_ctx, subst_one, substs_one.
  (* conv_pair *)
  - intros Γ i j A B a b A' B' a' b' hA _ hAA' [_ hA'] hBB' [hB hB'] haa' [ha ha'] hbb' [hb hb'].
    split. 1: eauto using typing.
    eapply type_conv.
    + eapply type_pair. 1: eassumption.
      * eapply pre_conv_ty_in_ctx_ty. all: eassumption.
      * eapply type_conv. all: eassumption.
      * eapply type_conv. 1: eassumption.
        eapply pre_subst_conv.
        all: eauto using validity_ty_ctx, subst_one, substs_one.
    + apply conv_sym. eapply conv_sigma. all: eassumption.
  (* conv_pi1 *)
  - intros Γ i j A B t A' B' t' hA _ hAA' [_ hA'] hBB' [hB hB'] htt' [ht ht'].
    split. 1: eauto using typing.
    eapply type_conv.
    + eapply type_pi1. 1: eassumption.
      * eapply pre_conv_ty_in_ctx_ty. all: eassumption.
      * eapply type_conv. 1: eassumption. eapply conv_sigma. all: eassumption.
    + apply conv_sym. assumption.
  (* conv_pi2 *)
  - intros Γ i j A B t A' B' t' hA _ hAA' [_ hA'] hBB' [hB hB'] htt' [ht ht'].
    split. 1: eauto using typing.
    eapply type_conv.
    + eapply type_pi2. 1: eassumption.
      * eapply pre_conv_ty_in_ctx_ty. all: eassumption.
      * eapply type_conv. 1: eassumption. eapply conv_sigma. all: eassumption.
    + apply conv_sym. eapply pre_subst_conv with (Γ := Γ ,, (i, A)).
      4-6: eassumption.
      * eauto using validity_ty_ctx.
      * eapply subst_one. eapply type_pi1. all: eassumption.
      * eapply substs_one. eapply conv_pi1. all: eassumption.
      * reflexivity.
  (* conv_rec *)
  - intros Γ l P t a b P' t' a' b' hP _ hPP' [_ hP'] htt' [ht ht'] haa' [ha ha'] hbb' [hb hb'].
    split. 1: eauto using typing.
    assert (hΓ : ⊢ Γ) by eauto using validity_ty_ctx.
    assert (hN : ⊢ Γ ,, (lzero , Nat)) by eauto using validity_ty_ctx.
    eapply type_conv.
    + eapply type_rec.
      * eassumption.
      * eassumption.
      * eapply type_conv. 1: eassumption.
        eapply pre_subst_conv. all: eauto using subst_one, substs_one, typing, conversion.
      * eapply pre_conv_ty_in_ctx_ty. 2: eassumption.
        -- eapply type_conv. 1: eassumption.
           eapply pre_subst_conv. 4-6: eassumption.
           all: eauto using subst_psucc, refl_subst, ctx_cons.
        -- assumption.
    + apply conv_sym. eapply pre_subst_conv.
      all: eauto using subst_one, substs_one.
  (* conv_pi2pair *)
  - intros Γ i j A B a b hA _ hB _ ha _ hb hBa.
    split. 2: assumption.
    eapply type_conv.
    + eapply type_pi2. 1,2: eassumption.
      eapply type_pair. all: eassumption.
    + eapply pre_subst_conv with (Γ := Γ ,, (i, A)).
      4,5: eassumption.
      * eauto using validity_ty_ctx.
      * eapply subst_one. eapply type_pi1. 1,2: eassumption. eapply type_pair. all: eassumption.
      * eapply substs_one. eapply conv_pi1pair. all: eassumption.
      * apply conv_refl. assumption.
      * reflexivity.
  (* conv_rec_succ *)
  - intros Γ l P t a b hP _ ht _ ha _ hb _.
    split. 1: eauto using typing.
    eapply subst_ty.
    + eauto using validity_ty_ctx.
    + eapply well_scons_alt.
      * apply subst_one. eassumption.
      * meta_conv. 1: eapply type_rec. all: eauto. all: eqtac.
    + eassumption.
    + eqtac.
  (* conv_eta_pi *)
  - intros Γ i j A B t hA _ hB _ ht _.
    split. 1: assumption.
    assert (hΓA : ⊢ Γ ,, (i, A)) by eauto using validity_ty_ctx.
    eapply type_lam. 1,2: eassumption.
    meta_conv.
    1: eapply type_app.
    + eapply type_ren. all: eauto using WellRen_S.
    + eapply type_ren. 1: eassumption.
      * eapply ctx_cons. 1: eassumption.
        eapply type_ren. all: eauto using WellRen_S.
      * eapply WellRen_up. 2: reflexivity. apply WellRen_S.
      * reflexivity.
    + eapply type_ren. all: eauto using WellRen_S.
    + eapply type_var. 1: assumption. constructor.
    + rasimpl. apply subst_var0_shift.
Qed.

Theorem validity_conv_left Γ l t u A :
  Γ ⊢< l > t ≡ u : A →
  Γ ⊢< l > t : A.
Proof.
  intros h. eapply validity_gen in h as [h1 h2]. assumption.
Qed.

Theorem validity_conv_right Γ l t u A :
  Γ ⊢< l > t ≡ u : A →
  Γ ⊢< l > u : A.
Proof.
  intros h. eapply validity_gen in h as [h1 h2]. assumption.
Qed.

Theorem validity_ty_ty Γ l t A :
  Γ ⊢< l > t : A →
  Γ ⊢< lsucc l > A : Sort l.
Proof.
  intros h. eapply validity_gen in h. assumption.
Qed.


Lemma validity_subst_conv_left Δ Γ σ τ :
  Δ ⊢s σ ≡ τ : Γ →
  Δ ⊢s σ : Γ.
Proof.
  intros h. induction h; eauto using validity_conv_left, WellSubst.
Qed.

Lemma subst_sym Δ Γ σ τ :
  ⊢ Δ →
  ⊢ Γ →
  Δ ⊢s σ ≡ τ : Γ →
  Δ ⊢s τ ≡ σ : Γ.
Proof.
  intros hΔ hΓ h. induction h; eauto using ConvSubst.
  inversion hΓ. subst.
  econstructor. 1: eauto.
  eapply conv_sym. eapply conv_conv. 1: eauto.
  eapply meta_conv_conv.
  - eapply conv_substs with (A := Sort l). all: eauto using validity_subst_conv_left.
  - reflexivity.
Qed.

Lemma validity_subst_conv_right Δ Γ σ τ :
  ⊢ Δ →
  ⊢ Γ →
  Δ ⊢s σ ≡ τ : Γ →
  Δ ⊢s τ : Γ.
Proof.
  intros. eapply subst_sym in H1; eauto. eapply validity_subst_conv_left; eauto.
Qed.

(** Stability of conversion under convertible substitutions (Proposition 2.4(2)). *)
Theorem subst_conv Γ l t u A Δ σ τ A' :
  ⊢ Δ →
  Δ ⊢s σ ≡ τ : Γ →
  Γ ⊢< l > t ≡ u : A →
  A' = A <[ σ ] →
  Δ ⊢< l > t <[ σ ] ≡ u <[ τ ] : A'.
Proof.
  intros. eauto using pre_subst_conv, validity_conv_left, validity_conv_right, validity_subst_conv_left.
Qed.

(** ** Context conversion (Proposition 2.4(3)) *)

Lemma validity_ctx_conv_left Γ Δ :
  ⊢ Γ ≡ Δ →
  ⊢ Γ.
Proof.
  intros h. induction h.
  - econstructor.
  - econstructor; eauto using validity_conv_left.
Qed.

Lemma ctx_conv_sym Γ Δ :
  ⊢ Γ ≡ Δ →
  ⊢ Δ ≡ Γ.
Proof.
  intros h. induction h.
  - econstructor.
  - econstructor; eauto.
    eapply conv_sym in H.
    eapply pre_conv_in_ctx_conv; eauto using validity_ctx_conv_left.
Qed.

Lemma validity_ctx_conv_right Γ Δ :
  ⊢ Γ ≡ Δ →
  ⊢ Δ.
Proof.
  intros. eauto using ctx_conv_sym, validity_ctx_conv_left.
Qed.

Theorem conv_in_ctx_ty Γ Δ l t A :
  ⊢ Γ ≡ Δ →
  Γ ⊢< l > t : A →
  Δ ⊢< l > t : A.
Proof.
  intros.
  eapply pre_conv_in_ctx_ty; eauto using validity_ctx_conv_right, ctx_conv_sym.
Qed.

Theorem conv_in_ctx_conv Γ Δ l t u A :
  ⊢ Γ ≡ Δ →
  Γ ⊢< l > t ≡ u : A →
  Δ ⊢< l > t ≡ u : A.
Proof.
  intros.
  eapply pre_conv_in_ctx_conv; eauto using validity_ctx_conv_right, ctx_conv_sym.
Qed.

Lemma conv_ty_in_ctx_conv Γ l A A' l' t u B :
  Γ ,, (l , A) ⊢< l' > t ≡ u : B →
  Γ ⊢< lsucc l > A ≡ A' : Sort l →
  Γ ,, (l , A') ⊢< l' > t ≡ u : B.
Proof.
  intros h hA.
  eapply conv_in_ctx_conv; eauto.
  apply conv_ccons; eauto using ctx_conv_refl, validity_ty_ctx, validity_conv_left.
Qed.

Lemma conv_ty_in_ctx_ty Γ l A A' l' t B :
  Γ ,, (l , A) ⊢< l' > t : B →
  Γ ⊢< lsucc l > A ≡ A' : Sort l →
  Γ ,, (l , A') ⊢< l' > t : B.
Proof.
  intros. eauto using pre_conv_ty_in_ctx_ty, validity_conv_right.
Qed.

(** ** Inversion (Proposition 2.4(5)) *)

Inductive type_inv_data : ctx → level → term → term → Prop :=
  | inv_data_var Γ l x A T
    (var_in_ctx : Γ ∋< l > x : A)
    (conv_ty : Γ ⊢< lsucc l > T ≡ A : Sort l)
    : type_inv_data Γ l (var x) T
  | inv_data_sort Γ l i T
    (lvl_eq : l = lsucc (lsucc i))
    (conv_ty : Γ ⊢< lsucc (lsucc (lsucc i)) > T ≡ Sort (lsucc i) : Sort (lsucc (lsucc i)))
    : type_inv_data Γ l (Sort i) T
  | inv_data_pi Γ l A B i j T
    (A_Wt : Γ ⊢< lsucc i > A : Sort i)
    (B_Wt : Γ ,, (i, A) ⊢< lsucc j > B : Sort j)
    (lvl_eq : l = lsucc (lmax i j))
    (conv_ty : Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)))
    : type_inv_data Γ l (Pi i j A B) T
  | inv_data_lam Γ l A B t i j T
    (A_Wt : Γ ⊢< lsucc i > A : Sort i)
    (B_Wt : Γ ,, (i, A) ⊢< lsucc j > B : Sort j)
    (t_Wt : Γ ,, (i , A) ⊢< j > t : B)
    (lvl_eq : l = lmax i j)
    (conv_ty : Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j))
    : type_inv_data Γ l (lam i j A B t) T
  | inv_data_app Γ A B t u i j T l
    (A_Wt : Γ ⊢< lsucc i > A : Sort i)
    (B_Wt : Γ ,, (i, A) ⊢< lsucc j > B : Sort j)
    (t_Wt : Γ ⊢< lmax i j > t : Pi i j A B)
    (u_Wt : Γ ⊢< i > u : A)
    (lvl_eq : l = j)
    (conv_ty : Γ ⊢< lsucc j > T ≡ B <[ u .. ] : Sort j)
    : type_inv_data Γ l (app i j A B t u) T
  | inv_data_sigma Γ l A B i j T
    (A_Wt : Γ ⊢< lsucc i > A : Sort i)
    (B_Wt : Γ ,, (i, A) ⊢< lsucc j > B : Sort j)
    (lvl_eq : l = lsucc (lmax i j))
    (conv_ty : Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)))
    : type_inv_data Γ l (Sigma i j A B) T
  | inv_data_pair Γ l A B a b i j T
    (A_Wt : Γ ⊢< lsucc i > A : Sort i)
    (B_Wt : Γ ,, (i, A) ⊢< lsucc j > B : Sort j)
    (a_Wt : Γ ⊢< i > a : A)
    (b_Wt : Γ ⊢< j > b : B <[ a .. ])
    (lvl_eq : l = lmax i j)
    (conv_ty : Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j))
    : type_inv_data Γ l (pair i j A B a b) T
  | inv_data_pi1 Γ l A B t i j T
    (A_Wt : Γ ⊢< lsucc i > A : Sort i)
    (B_Wt : Γ ,, (i, A) ⊢< lsucc j > B : Sort j)
    (t_Wt : Γ ⊢< lmax i j > t : Sigma i j A B)
    (lvl_eq : l = i)
    (conv_ty : Γ ⊢< lsucc i > T ≡ A : Sort i)
    : type_inv_data Γ l (pi1 i j A B t) T
  | inv_data_pi2 Γ l A B t i j T
    (A_Wt : Γ ⊢< lsucc i > A : Sort i)
    (B_Wt : Γ ,, (i, A) ⊢< lsucc j > B : Sort j)
    (t_Wt : Γ ⊢< lmax i j > t : Sigma i j A B)
    (lvl_eq : l = j)
    (conv_ty : Γ ⊢< lsucc j > T ≡ B <[ (pi1 i j A B t) .. ] : Sort j)
    : type_inv_data Γ l (pi2 i j A B t) T
  | inv_data_unit Γ l i T
    (lvl_eq : l = lsucc i)
    (conv_ty : Γ ⊢< lsucc (lsucc i) > T ≡ Sort i : Sort (lsucc i))
    : type_inv_data Γ l (Unit i) T
  | inv_data_star Γ l i T
    (lvl_eq : l = i)
    (conv_ty : Γ ⊢< lsucc i > T ≡ Unit i : Sort i)
    : type_inv_data Γ l (star i) T
  | inv_data_nat Γ l T
    (lvl_eq : l = lsucc lzero)
    (conv_ty : Γ ⊢< lsucc (lsucc lzero) > T ≡ Sort lzero : Sort (lsucc lzero))
    : type_inv_data Γ l Nat T
  | inv_data_zero Γ l T
    (lvl_eq : l = lzero)
    (conv_ty : Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero)
    : type_inv_data Γ l zero T
  | inv_data_succ Γ l t T
    (t_Wt : Γ ⊢< lzero > t : Nat)
    (lvl_eq : l = lzero)
    (conv_ty : Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero)
    : type_inv_data Γ l (succ t) T
  | inv_data_rec Γ l k P t a b T
    (P_Wt : Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l)
    (t_Wt : Γ ⊢< lzero > t : Nat)
    (a_Wt : Γ ⊢< l > a : P <[ zero .. ])
    (b_Wt : Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ])
    (lvl_eq : k = l)
    (conv_ty : Γ ⊢< lsucc l > T ≡ P <[ t .. ] : Sort l)
    : type_inv_data Γ k (rec l P t a b) T.

Lemma type_inv Γ l t T :
  Γ ⊢< l > t : T →
  type_inv_data Γ l t T.
Proof.
  intros h.
  apply validity_ty_ty in h as hT.
  induction h.
  all: try solve [ econstructor ; eauto using conv_refl ].
  eapply validity_conv_left in H as hA.
  eapply IHh in hA as ih.
  inversion ih ; subst ; econstructor ; eauto using conv_sym, conv_trans.
Qed.

(** ** Uniqueness of types (Proposition 2.4(6)) *)

Theorem var_unique Γ l x A l' A' :
  Γ ∋< l > x : A →
  Γ ∋< l' > x : A' →
  l = l' ∧ A = A'.
Proof.
  induction x in Γ, l, l', A, A' |- *; intros h h'.
  - inversion h; subst. inversion h'; subst. split; reflexivity.
  - inversion h; subst. inversion h'; subst.
    match goal with
    | h1 : ?Δ ∋< l > x : _, h2 : ?Δ ∋< l' > x : _ |- _ =>
      destruct (IHx _ _ _ _ _ h1 h2) as [-> ->]
    end.
    split; reflexivity.
Qed.

Theorem type_sort_unique Γ l l' t A B :
  Γ ⊢< l > t : A →
  Γ ⊢< l' > t : B →
  Γ ⊢< lsucc l > A ≡ B : Sort l ∧ l = l'.
Proof.
  intros h h'.
  induction h in l', B, h' |- *.
  2-15: eapply type_inv in h' ; inversion h' ; subst ; eauto 15 using conv_sym.
  - eapply type_inv in h'. inversion h'. subst.
    match goal with
    | h1 : Γ ∋< l > x : A, h2 : Γ ∋< l' > x : _ |- _ =>
      destruct (var_unique _ _ _ _ _ _ h1 h2) as [-> ->]
    end.
    eauto using conv_sym.
  - eapply IHh in h' as [hA ->]. eauto using conv_sym, conv_trans.
Qed.

Corollary type_unique Γ l l' t A B :
  Γ ⊢< l > t : A →
  Γ ⊢< l' > t : B →
  Γ ⊢< lsucc l > A ≡ B : Sort l.
Proof.
  intros h h'. destruct (type_sort_unique _ _ _ _ _ _ h h') as [hA _]. assumption.
Qed.

Corollary sort_unique Γ l l' t A B :
  Γ ⊢< l > t : A →
  Γ ⊢< l' > t : B →
  l = l'.
Proof.
  intros h h'. destruct (type_sort_unique _ _ _ _ _ _ h h') as [_ hl]. assumption.
Qed.


End Make.
