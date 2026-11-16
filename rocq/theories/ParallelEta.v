(** * Parallel η-expansion (Section 5.6) *)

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

Lemma ren_up_subst_var0 s :
  (up_ren S ⋅ s) <[ (var 0) .. ] = s.
Proof.
  rasimpl. apply subst_var0_shift.
Qed.

(** ** Substitution (Lemma 5.13) *)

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

Ltac peta_subst_conv :=
  eapply subst_conv ; [ eauto with binders | eauto with binders | eassumption | try reflexivity ].

(** Lemma 5.13 *)
Lemma peta_subst Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  ∀ Δ σ τ,
    ⊢ Δ →
    Δ ⊢s σ ⇛η τ : Γ →
    Δ ⊢< l > t <[ σ ] ⇛η u <[ τ ] : T <[ σ ].
Proof.
  induction 1 ; intros Δ σ τ hΔ hσ ; peta_typing ; conv_typing ; cbn.
  all: pose proof (PSubst_conv _ _ _ _ hσ).
  all: pose proof (PSubst_typing _ _ _ _ hσ).
  all: try solve [ eauto using varty_ps_subst ].
  all: try solve [ econstructor ; eauto ].
  all: try solve [ eapply meta_conv_peta ; [ econstructor ; first [ peta_subst_ih | peta_subst_conv ] | eqtac ] ].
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

(** The identity substitution between convertible contexts. *)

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


Lemma PSubst_id Γ :
  ⊢ Γ →
  Γ ⊢s var ⇛η var : Γ.
Proof.
  intros h. apply PSubst_id_conv. apply ctx_conv_refl. assumption.
Qed.

Lemma PSubst_one Γ l A u u' :
  Γ ⊢< l > u ⇛η u' : A →
  Γ ⊢s u .. ⇛η u' .. : Γ ,, (l , A).
Proof.
  intros h. apply ps_scons_alt.
  - apply PSubst_id. eauto using peta_ctx.
  - rasimpl. assumption.
Qed.

Lemma PSubst_two Γ l P n n' r r' :
  Γ ⊢< lzero > n ⇛η n' : Nat →
  Γ ⊢< l > r ⇛η r' : P <[ n .. ] →
  Γ ⊢s (r .: n ..) ⇛η (r' .: n' ..) : Γ ,, (lzero , Nat) ,, (l , P).
Proof.
  intros hn hr. apply ps_scons_alt.
  - apply PSubst_one. assumption.
  - rasimpl. assumption.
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

(** ** Stacking expansions (Lemma 5.11) *)

(** Lemma 5.11(1) *)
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
  neg Γ T h →
  Γ ⊢< l > eta_exp h t ⇛η eta_exp h t' : T.
Proof.
  intros htt hTh.
  pose proof (neg_inv _ _ _ hTh) as hcomp.
  destruct (eta_typing _ _ _ _ _ (peta_typing_l _ _ _ _ _ htt) hTh) as (-> & _ & _).
  destruct hTh as [hh hT].
  eapply peta_conv_ty_sym. 2: eassumption.
  eapply peta_conv_ty in htt. 2: eassumption.
  destruct hh as [i j A B | i j A B | k].
  - cbn in *. destruct hcomp as [hAty hBty].
    assert (hΓA : ⊢ Γ ,, (i , A)) by eauto using ctx_cons, validity_ty_ctx.
    econstructor. 1,2: apply conv_refl ; assumption.
    eapply meta_conv_peta. 1: econstructor.
    + apply conv_refl. exact (ty_weak _ _ _ (Sort i) _ _ hAty hAty).
    + apply conv_refl. eapply type_ren. 1: eassumption.
      * econstructor. 1: assumption. exact (ty_weak _ _ _ (Sort i) _ _ hAty hAty).
      * eapply WellRen_up. 2: reflexivity. apply WellRen_S.
      * reflexivity.
    + eapply peta_weak in htt. 2: exact hAty. exact htt.
    + constructor. 1: eauto using ctx_cons, ty_weak.
      constructor.
    + rasimpl. apply subst_var0_shift.
  - cbn in *. destruct hcomp as [hAty hBty].
    econstructor. 1,2: apply conv_refl ; assumption.
    + econstructor. 1,2: apply conv_refl ; assumption. assumption.
    + econstructor. 1,2: apply conv_refl ; assumption. assumption.
  - apply peta_refl. constructor. 2: eauto using peta_ctx.
    eapply unit_on_unit_type. eapply peta_typing_l. eassumption.
Qed.

(** Lemma 5.11(2) *)
Lemma peta_stack Γ l t t' T H :
  Γ ⊢< l > t ⇛η t' : T →
  neg_forms Γ T H →
  Γ ⊢< l > etas H t ⇛η etas H t' : T.
Proof.
  intros h hH. induction hH. 1: assumption.
  cbn. apply peta_eta. all: assumption.
Qed.

(** ** Inversion (Lemma 5.12)

  [pcong Γ l t c T] is the congruence step [Γ ⊢< l > t ⇛η° c : T] of Section 5.6:
  [Γ ⊢< l > t ⇛η c : T] is derivable by a congruence rule followed by conversion
  rules: [c] has the same constructor and levels as [t],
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
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ,, (i , A) ⊢< j > t ⇛η t' : B →
    l = lmax i j →
    Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j) →
    pcong Γ l (lam i j A B t) (lam i j A' B' t') T
| pc_app i j A B t u A' B' t' u' T :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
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
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< i > a ⇛η a' : A →
    Γ ⊢< j > b ⇛η b' : B <[ a .. ] →
    l = lmax i j →
    Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j) →
    pcong Γ l (pair i j A B a b) (pair i j A' B' a' b') T
| pc_pi1 i j A B t A' B' t' T :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B →
    l = i →
    Γ ⊢< lsucc i > T ≡ A : Sort i →
    pcong Γ l (pi1 i j A B t) (pi1 i j A' B' t') T
| pc_pi2 i j A B t A' B' t' T :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B →
    l = j →
    Γ ⊢< lsucc j > T ≡ B <[ (pi1 i j A B t) .. ] : Sort j →
    pcong Γ l (pi2 i j A B t) (pi2 i j A' B' t') T
| pc_unit k T :
    unit_on = true →
    ⊢ Γ →
    l = lsucc k →
    Γ ⊢< lsucc (lsucc k) > T ≡ Sort k : Sort (lsucc k) →
    pcong Γ l (Unit k) (Unit k) T
| pc_star k T :
    unit_on = true →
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

(** Lemma 5.12 *)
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

(** Inversion of [pcong] for each constructor. *)

Lemma pc_lam_inv Γ l i j A B t c T :
  pcong Γ l (lam i j A B t) c T →
  ∃ A' B' t', c = lam i j A' B' t' ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
    Γ ,, (i , A) ⊢< j > t ⇛η t' : B ∧
    l = lmax i j ∧
    Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j).
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pc_app_inv Γ l i j A B t u c T :
  pcong Γ l (app i j A B t u) c T →
  ∃ A' B' t' u', c = app i j A' B' t' u' ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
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
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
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
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B ∧
    l = i ∧
    Γ ⊢< lsucc i > T ≡ A : Sort i.
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Lemma pc_pi2_inv Γ l i j A B t c T :
  pcong Γ l (pi2 i j A B t) c T →
  ∃ A' B' t', c = pi2 i j A' B' t' ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B ∧
    l = j ∧
    Γ ⊢< lsucc j > T ≡ B <[ (pi1 i j A B t) .. ] : Sort j.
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

(** ** Further properties (Section 5.6)

  Substitution (Lemma 5.13) is shown at the beginning of this file. *)

(** ** No expansions at [Nat] (Remark 5.14) *)

Lemma peta_nat_cong `{HI : Injectivity} Γ l t v T :
  Γ ⊢< l > t ⇛η v : T →
  Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero →
  pcong Γ l t v T.
Proof.
  intros h hT.
  destruct (peta_inv _ _ _ _ _ h) as (Hs & c & -> & hH & hc).
  destruct hH as [| h' Hs hh hH].
  - assumption.
  - exfalso. eapply neg_nat. all: eassumption.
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
  - exfalso. eapply neg_nat. all: eassumption.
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
  - exfalso. eapply neg_nat. all: eassumption.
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

Section EtaStar.

Context `{HI : Injectivity}.


Lemma neg_forms_pi Γ i j A B H :
  neg_forms Γ (Pi i j A B) H →
  Γ ⊢< lsucc (lmax i j) > Pi i j A B : Sort (lmax i j) →
  Forall (λ h, ∃ i' j' A' B', h = Pi i' j' A' B') H.
Proof.
  intros hH hT. eapply Forall_impl. 2: exact hH.
  intros h hh.
  assert (hc : canonical_conv Γ (Pi i j A B) h).
  { eapply neg_canonical. 1: eassumption. 1: constructor. apply conv_refl. eassumption. }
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
  { eapply neg_canonical. 1: eassumption. 1: constructor. apply conv_refl. eassumption. }
  inversion hc. eauto.
Qed.

End EtaStar.

End Make.
