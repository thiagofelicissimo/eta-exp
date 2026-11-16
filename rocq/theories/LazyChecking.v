(** * Lazy conversion checking (Section 8)

  The results of Section 8 about the conversion checkers of proof assistants: the
  failure of the injectivity of spines at all types with unit types (Section 8.2), and,
  in the variant without unit types ([unit_on = false], Levels.v), weak head
  normalisation (Theorem 8.4), strengthening (Lemma 8.5) and the injectivity of spines at
  all types (Proposition 8.6). The checkers themselves are not formalised. *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require SpineInjectivity.

Module Make (Import L : Levels).

Include SpineInjectivity.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Injectivity of spines fails at unit types (Section 8.2)

  In the context [x : ℕ → 𝟏₀], the spines [x 0] and [x 1] are convertible, by the
  η-rule for the unit type, but not related by spine comparison, since [0] and [1] are
  not convertible. *)

Definition nat_to_unit : term := Pi lzero lzero Nat (Unit lzero).

Definition ctx_unit : ctx := ∙ ,, (lmax lzero lzero , nat_to_unit).

Definition x_app (n : term) : term := app lzero lzero Nat (Unit lzero) (var 0) n.

Section Counterexample.

Context (hon : unit_on = true).

Lemma ctx_unit_wf : ⊢ ctx_unit.
Proof.
  constructor. 1: constructor.
  unfold nat_to_unit. constructor.
  - constructor. constructor.
  - constructor. 1: exact hon. constructor. 1: constructor. constructor. constructor.
Qed.

Lemma x_app_typing n :
  ctx_unit ⊢< lzero > n : Nat →
  ctx_unit ⊢< lzero > x_app n : Unit lzero.
Proof.
  intros hn.
  pose proof ctx_unit_wf as hΓ.
  assert (hN : ctx_unit ⊢< lsucc lzero > Nat : Sort lzero) by (constructor ; assumption).
  assert (hU : ctx_unit ,, (lzero , Nat) ⊢< lsucc lzero > Unit lzero : Sort lzero).
  { constructor. 1: exact hon. constructor. 1: assumption. assumption. }
  eapply meta_conv.
  - unfold x_app. econstructor. 1,2,4: eassumption.
    eapply meta_conv.
    + constructor. 1: assumption. constructor.
    + reflexivity.
  - reflexivity.
Qed.

Lemma x_app_conv :
  ctx_unit ⊢< lzero > x_app zero ≡ x_app (succ zero) : Unit lzero.
Proof.
  pose proof ctx_unit_wf as hΓ.
  assert (h0 : ctx_unit ⊢< lzero > zero : Nat) by (constructor ; assumption).
  assert (h1 : ctx_unit ⊢< lzero > succ zero : Nat) by (constructor ; assumption).
  eapply conv_trans.
  - apply conv_eta_unit. 1: exact hon. apply x_app_typing. assumption.
  - apply conv_sym. apply conv_eta_unit. 1: exact hon. apply x_app_typing. assumption.
Qed.

Context `{HI : Injectivity}.

Lemma x_app_not_spine_cmp :
  ¬ ctx_unit ⊢ x_app zero ∼ne x_app (succ zero).
Proof.
  intros h. unfold x_app in h. inversion h. subst.
  pose proof ctx_unit_wf as hΓ.
  assert (hz : ctx_unit ⊢nf< lzero > zero : Nat) by (constructor ; assumption).
  assert (hs : ctx_unit ⊢nf< lzero > succ zero : Nat) by (constructor ; assumption).
  match goal with
  | hu : _ ⊢< _ > zero ≡ succ zero : _ |- _ => pose proof (long_unique _ _ _ _ _ hz hs hu) as e
  end.
  cbn in e. discriminate.
Qed.

End Counterexample.

(** ** Weak head reduction and renamings *)

Lemma red_w_ren_inv ρ t u :
  ρ ⋅ t →w u →
  ∃ u0, t →w u0 ∧ u = ρ ⋅ u0.
Proof.
  induction t in ρ, u |- * ; intros h ; cbn in h ; inversion h ; subst.
  all: repeat match goal with
    | H : _ = ?r ⋅ ?t |- _ =>
      destruct t ; cbn in H ; try discriminate ; inversion H ; subst ; clear H
    end.
  all: try solve [ eexists ; split ; [ constructor | asimpl ; reflexivity ] ].
  all: match goal with
    | ih : ∀ ρ u, ρ ⋅ ?t →w u → _, H : ?r ⋅ ?t →w _ |- _ =>
      destruct (ih _ _ H) as (u0 & hu0 & ->) ;
      eexists ; split ; [ constructor ; eassumption | reflexivity ]
    end.
Qed.

Lemma spine_ren_inv ρ t :
  spine (ρ ⋅ t) →
  spine t.
Proof.
  induction t in ρ |- *. all: cbn. all: intros h. all: inversion h ; subst.
  all: constructor. all: eauto.
Qed.

Lemma whnf_ren_inv ρ t :
  whnf (ρ ⋅ t) →
  whnf t.
Proof.
  intros h. destruct t. all: cbn in h.
  all: try solve [ eauto using spine, canonical ].
  all: apply whnf_ne ; apply (spine_ren_inv ρ) ; cbn.
  all: inversion h ; subst.
  all: first [ assumption | match goal with hc : canonical _ |- _ => inversion hc end ].
Qed.

Lemma pos_or_spine_ren_inv ρ C :
  pos_or_spine (ρ ⋅ C) →
  pos_or_spine C.
Proof.
  intros h. destruct C. all: cbn in h.
  all: try solve [ constructor ].
  all: apply pos_spine ; apply (spine_ren_inv ρ) ; cbn.
  all: inversion h ; subst ; assumption.
Qed.

Lemma red_w_star_ren_inv ρ t s :
  ρ ⋅ t →w* s →
  whnf s →
  ∃ s0, t ↘w s0.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (ρ ⋅ t) as t' eqn:e. induction h in t, e |- * ; intros hs ; subst.
  - exists t. split. 1: apply rt_refl. eapply whnf_ren_inv. eassumption.
  - destruct (red_w_ren_inv _ _ _ H) as (u0 & hu0 & ->).
    destruct (IHh u0 eq_refl hs) as (s0 & hs0 & hs0').
    exists s0. split. 2: assumption.
    eapply rt_trans. 2: eassumption. apply rt_step. assumption.
Qed.

(** ** Weak head normalisation without unit types (Theorem 8.4) *)

(** A term is weak head normalising if it has a weak head normal form
  (Definition 8.3). *)
Definition whn (t : term) : Prop := ∃ s, t ↘w s.

(** An elimination whose weak head reduction terminates has a principal argument whose
  weak head reduction terminates. *)
Lemma whn_elim (f : term → term) t s :
  (∀ m m', m →w m' → f m →w f m') →
  (∀ m c, f m →w c → (∃ m', m →w m' ∧ c = f m') ∨ whnf m) →
  (∀ m, whnf (f m) → whnf m) →
  f t →w* s →
  whnf s →
  whn t.
Proof.
  intros hcong hinv hwf h. apply clos_rt_rt1n_iff in h.
  remember (f t) as ft eqn:e. induction h in t, e |- * ; intros hs ; subst.
  - exists t. split. 1: apply rt_refl. apply hwf. assumption.
  - destruct (hinv _ _ H) as [(m' & hm' & ->) | hw].
    + destruct (IHh m' eq_refl hs) as (s0 & hs0 & hs0').
      exists s0. split. 2: assumption.
      eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + exists t. split. 1: apply rt_refl. assumption.
Qed.

(** The claim in the proof of Theorem 8.4: without unit types, a term with a derivation
  of the algorithm is weak head normalising. *)
Lemma algo_whn :
  unit_on = false →
  (∀ Γ t v T, Γ ⊢ t ↘nf v : T → whn t) ∧
  (∀ Γ t v C, Γ ⊢ t ↘nfw v : C → whn t) ∧
  (∀ Γ m n T, Γ ⊢ m ↘ne n : T → True) ∧
  (∀ Γ m n C, Γ ⊢ m ↘new n : C → True).
Proof.
  intros hoff.
  apply algo_mutind. all: try solve [ intros ; auto ].
  all: try solve [ intros ; eexists ; eassumption ].
  - (* Π *)
    intros Γ i j A B t v _ (s & hs & hs').
    assert (h1 : whn (S ⋅ t)).
    { eapply (whn_elim (λ m, app i j (S ⋅ A) (up_ren S ⋅ B) m (var 0))). 4,5: eassumption.
      - intros m m' hm. constructor. assumption.
      - intros m c hc. inversion hc. all: subst.
        + right. apply whnf_lam.
        + left. eexists. split. 1: eassumption. reflexivity.
      - intros m hm. inversion hm as [C hC | | | | | | ? hsp]. 1: inversion hC.
        inversion hsp. subst. apply whnf_ne. assumption. }
    destruct h1 as (s0 & hs0 & hs0'). eapply red_w_star_ren_inv. all: eassumption.
  - (* unit *)
    intros. congruence.
  - (* Σ *)
    intros Γ i j A B t v1 v2 _ (s & hs & hs') _ _.
    eapply (whn_elim (pi1 i j A B)). 4,5: eassumption.
    + intros m m' hm. constructor. assumption.
    + intros m c hc. inversion hc. all: subst.
      * right. apply whnf_pair.
      * left. eexists. split. 1: eassumption. reflexivity.
    + intros m hm. inversion hm as [C hC | | | | | | ? hsp]. 1: inversion hC.
      inversion hsp. subst. apply whnf_ne. assumption.
Qed.

(** Theorem 8.4 *)
Theorem whn_no_unit `{HI : Injectivity} Γ l t u T :
  unit_on = false →
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢nf< l > u : T →
  whn t.
Proof.
  intros hoff h hu.
  destruct (algo_complete _ _ _ _ _ h hu) as (v & hv & _).
  eapply (proj1 (algo_whn hoff)). eassumption.
Qed.

(** ** Strengthening (Lemma 8.5)

  The algorithm only reads the types of the variables that occur in the terms it
  normalises, and weak head reduction creates no free variables, so a derivation of the
  algorithm on a renamed term is the renaming of a derivation on the original term.
  [ren_inv Γ Δ ρ] states that the renaming [ρ] is injective, and that the types in [Δ]
  of the variables in its image are the renamings of their types in [Γ]. *)

Definition ren_inv (Γ Δ : ctx) (ρ : nat → nat) : Prop :=
  (∀ x y, ρ x = ρ y → x = y) ∧
  (∀ x l A', Δ ∋< l > ρ x : A' → ∃ A, A' = ρ ⋅ A ∧ Γ ∋< l > x : A).

Lemma ren_inv_S Γ l C :
  ren_inv Γ (Γ ,, (l , C)) S.
Proof.
  split.
  - intros x y e. injection e. auto.
  - intros x k A' h. inversion h. subst. eexists. split. 2: eassumption. reflexivity.
Qed.

Lemma ren_inv_up Γ Δ ρ l A :
  ren_inv Γ Δ ρ →
  ren_inv (Γ ,, (l , A)) (Δ ,, (l , ρ ⋅ A)) (up_ren ρ).
Proof.
  intros [hinj hty]. split.
  - intros [| x] [| y] e. all: cbn in e. all: unfold funcomp in e. all: try discriminate.
    1: reflexivity. f_equal. apply hinj. injection e. auto.
  - intros [| x] k A' h. all: cbn in h. all: unfold funcomp in h.
    + inversion h. subst. exists (S ⋅ A). split. 2: constructor. asimpl. reflexivity.
    + inversion h. subst.
      match goal with hx : varty _ (ρ x) _ _ |- _ => destruct (hty _ _ _ hx) as (A1 & -> & hA1) end.
      exists (S ⋅ A1). split. 2: constructor ; assumption. asimpl. reflexivity.
Qed.

Lemma red_w_star_ren_inv' ρ t s :
  ρ ⋅ t →w* s →
  ∃ s0, s = ρ ⋅ s0 ∧ t →w* s0.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (ρ ⋅ t) as t' eqn:e. induction h in t, e |- * ; subst.
  - exists t. split. 1: reflexivity. apply rt_refl.
  - destruct (red_w_ren_inv _ _ _ H) as (u0 & hu0 & ->).
    destruct (IHh u0 eq_refl) as (s0 & -> & hs0).
    exists s0. split. 1: reflexivity.
    eapply rt_trans. 2: eassumption. apply rt_step. assumption.
Qed.

Lemma red_w_nf_ren_inv ρ t s :
  ρ ⋅ t ↘w s →
  ∃ s0, s = ρ ⋅ s0 ∧ t ↘w s0.
Proof.
  intros [h hs]. destruct (red_w_star_ren_inv' _ _ _ h) as (s0 & -> & hs0).
  exists s0. split. 1: reflexivity. split. 1: assumption. eapply whnf_ren_inv. eassumption.
Qed.

Ltac rinv :=
  repeat match goal with
  | e : ?c = ?r ⋅ ?t |- _ =>
    is_var t ; destruct t ; cbn in e ; try discriminate ;
    first [ injection e as ; subst | clear e ]
  end.

Lemma algo_ren_inv :
  (∀ Δ t' v T', Δ ⊢ t' ↘nf v : T' →
    ∀ Γ ρ t T, ren_inv Γ Δ ρ → t' = ρ ⋅ t → T' = ρ ⋅ T →
    ∃ v0, v = ρ ⋅ v0 ∧ Γ ⊢ t ↘nf v0 : T) ∧
  (∀ Δ t' v C', Δ ⊢ t' ↘nfw v : C' →
    ∀ Γ ρ t C, ren_inv Γ Δ ρ → t' = ρ ⋅ t → C' = ρ ⋅ C →
    ∃ v0, v = ρ ⋅ v0 ∧ Γ ⊢ t ↘nfw v0 : C) ∧
  (∀ Δ m' n T', Δ ⊢ m' ↘ne n : T' →
    ∀ Γ ρ m, ren_inv Γ Δ ρ → m' = ρ ⋅ m →
    ∃ n0 T0, n = ρ ⋅ n0 ∧ T' = ρ ⋅ T0 ∧ Γ ⊢ m ↘ne n0 : T0) ∧
  (∀ Δ m' n C', Δ ⊢ m' ↘new n : C' →
    ∀ Γ ρ m, ren_inv Γ Δ ρ → m' = ρ ⋅ m →
    ∃ n0 C0, n = ρ ⋅ n0 ∧ C' = ρ ⋅ C0 ∧ Γ ⊢ m ↘new n0 : C0).
Proof.
  apply algo_mutind.
  - (* weak head normal form of the type *)
    intros Δ t' v T' C' hTC hw ihw Γ ρ t T hρ -> ->.
    destruct (red_w_nf_ren_inv _ _ _ hTC) as (C0 & -> & hC0).
    destruct (ihw Γ ρ t C0 hρ eq_refl eq_refl) as (v0 & -> & hv0).
    exists v0. split. 1: reflexivity. econstructor. all: eassumption.
  - (* Π *)
    intros Δ i j A B t' v h ih Γ ρ t C hρ -> eC. rinv.
    match goal with |- context [ _ ⊢ ?t ↘nfw _ : Pi ?i ?j ?A ?B ] =>
      destruct (ih (Γ ,, (i , A)) (up_ren ρ) (app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0)) B)
        as (v0 & -> & hv0) ;
      [ apply ren_inv_up ; assumption | asimpl ; reflexivity | reflexivity | ] ;
      exists (lam i j A B v0)
    end.
    split. 1: reflexivity. constructor. assumption.
  - (* unit *)
    intros Δ l t' hon Γ ρ t C hρ -> eC. rinv.
    eexists. split. 2: (constructor ; assumption). reflexivity.
  - (* Σ *)
    intros Δ i j A B t' v1 v2 h1 ih1 h2 ih2 Γ ρ t C hρ -> eC. rinv.
    match goal with |- context [ _ ⊢ ?t ↘nfw _ : Sigma ?i ?j ?A ?B ] =>
      destruct (ih1 Γ ρ (pi1 i j A B t) A hρ eq_refl eq_refl) as (v01 & -> & hv01) ;
      destruct (ih2 Γ ρ (pi2 i j A B t) (B <[ (pi1 i j A B t) .. ]) hρ eq_refl)
        as (v02 & -> & hv02) ;
      [ asimpl ; reflexivity | ] ;
      exists (pair i j A B v01 v02)
    end.
    split. 1: reflexivity. constructor. all: assumption.
  - (* zero *)
    intros Δ t' hw Γ ρ t C hρ -> eC. rinv.
    destruct (red_w_nf_ren_inv _ _ _ hw) as (s0 & e & hs0). rinv.
    eexists. split. 2: (constructor ; eassumption). reflexivity.
  - (* successor *)
    intros Δ t' m' v hw h ih Γ ρ t C hρ -> eC. rinv.
    destruct (red_w_nf_ren_inv _ _ _ hw) as (s0 & e & hs0). rinv.
    match goal with hs : _ ↘w succ ?m |- _ =>
      destruct (ih Γ ρ m Nat hρ eq_refl eq_refl) as (v0 & -> & hv0)
    end.
    eexists. split. 2: (econstructor ; eassumption). reflexivity.
  - (* universe *)
    intros Δ l t' k hw Γ ρ t C hρ -> eC. rinv.
    destruct (red_w_nf_ren_inv _ _ _ hw) as (s0 & e & hs0). rinv.
    eexists. split. 2: (constructor ; eassumption). reflexivity.
  - (* unit type *)
    intros Δ l t' k hon hw Γ ρ t C hρ -> eC. rinv.
    destruct (red_w_nf_ren_inv _ _ _ hw) as (s0 & e & hs0). rinv.
    eexists. split. 2: (constructor ; eassumption). reflexivity.
  - (* natural numbers *)
    intros Δ l t' hw Γ ρ t C hρ -> eC. rinv.
    destruct (red_w_nf_ren_inv _ _ _ hw) as (s0 & e & hs0). rinv.
    eexists. split. 2: (constructor ; eassumption). reflexivity.
  - (* Π type *)
    intros Δ l t' i j A B vA vB hw hA ihA hB ihB Γ ρ t C hρ -> eC. rinv.
    destruct (red_w_nf_ren_inv _ _ _ hw) as (s0 & e & hs0). rinv.
    match goal with hs : _ ↘w Pi ?i ?j ?A ?B |- _ =>
      destruct (ihA Γ ρ A (Sort i) hρ eq_refl eq_refl) as (vA0 & -> & hvA0) ;
      destruct (ihB (Γ ,, (i , A)) (up_ren ρ) B (Sort j)) as (vB0 & -> & hvB0) ;
      [ apply ren_inv_up ; assumption | reflexivity | reflexivity | ] ;
      exists (Pi i j vA0 vB0)
    end.
    split. 1: reflexivity. econstructor. all: eassumption.
  - (* Σ type *)
    intros Δ l t' i j A B vA vB hw hA ihA hB ihB Γ ρ t C hρ -> eC. rinv.
    destruct (red_w_nf_ren_inv _ _ _ hw) as (s0 & e & hs0). rinv.
    match goal with hs : _ ↘w Sigma ?i ?j ?A ?B |- _ =>
      destruct (ihA Γ ρ A (Sort i) hρ eq_refl eq_refl) as (vA0 & -> & hvA0) ;
      destruct (ihB (Γ ,, (i , A)) (up_ren ρ) B (Sort j)) as (vB0 & -> & hvB0) ;
      [ apply ren_inv_up ; assumption | reflexivity | reflexivity | ] ;
      exists (Sigma i j vA0 vB0)
    end.
    split. 1: reflexivity. econstructor. all: eassumption.
  - (* neutral terms *)
    intros Δ t' s' n C' T' hC hw h ih Γ ρ t C hρ -> ->.
    destruct (red_w_nf_ren_inv _ _ _ hw) as (s0 & -> & hs0).
    destruct (ih Γ ρ s0 hρ eq_refl) as (n0 & T0 & -> & -> & hn0).
    exists n0. split. 1: reflexivity. econstructor. 2,3: eassumption.
    eapply pos_or_spine_ren_inv. eassumption.
  - (* variables *)
    intros Δ x' l A' hx Γ ρ m [hinj hty] e. rinv.
    destruct (hty _ _ _ hx) as (A & -> & hA).
    match goal with hA : varty _ ?x _ A |- _ => exists (var x), A end.
    refine (conj eq_refl (conj eq_refl _)). eapply algo_var. eassumption.
  - (* applications *)
    intros Δ i j A B i' j' A' B' m' q' n v hm ihm hq ihq Γ ρ m hρ e. rinv.
    match goal with |- context [ _ ⊢ app _ _ _ _ ?m ?q ↘ne _ : _ ] =>
      destruct (ihm Γ ρ m hρ eq_refl) as (n0 & C0 & -> & eC & hn0) ; rinv ;
      match goal with hn : _ ⊢ m ↘new _ : Pi ?i ?j ?A ?B |- _ =>
        destruct (ihq Γ ρ q A hρ eq_refl eq_refl) as (v0 & -> & hv0) ;
        exists (app i j A B n0 v0), (B <[ q .. ])
      end
    end.
    split. 1: reflexivity. split. 1: (asimpl ; reflexivity). econstructor. all: eassumption.
  - (* first projections *)
    intros Δ i j A B i' j' A' B' m' n hm ihm Γ ρ m hρ e. rinv.
    match goal with |- context [ _ ⊢ pi1 _ _ _ _ ?m ↘ne _ : _ ] =>
      destruct (ihm Γ ρ m hρ eq_refl) as (n0 & C0 & -> & eC & hn0) ; rinv ;
      match goal with hn : _ ⊢ m ↘new _ : Sigma ?i ?j ?A ?B |- _ =>
        exists (pi1 i j A B n0), A
      end
    end.
    split. 1: reflexivity. split. 1: reflexivity. econstructor. eassumption.
  - (* second projections *)
    intros Δ i j A B i' j' A' B' m' n hm ihm Γ ρ m hρ e. rinv.
    match goal with |- context [ _ ⊢ pi2 _ _ _ _ ?m ↘ne _ : _ ] =>
      destruct (ihm Γ ρ m hρ eq_refl) as (n0 & C0 & -> & eC & hn0) ; rinv ;
      match goal with hn : _ ⊢ m ↘new _ : Sigma ?i ?j ?A ?B |- _ =>
        exists (pi2 i j A B n0), (B <[ (pi1 i j A B m) .. ])
      end
    end.
    split. 1: reflexivity. split. 1: (asimpl ; reflexivity). econstructor. eassumption.
  - (* recursors *)
    intros Δ l P' m' a' b' n V v1 v2 hm ihm hP ihP ha iha hb ihb Γ ρ m hρ e. rinv.
    match goal with |- context [ _ ⊢ rec ?l ?P ?m ?a ?b ↘ne _ : _ ] =>
      destruct (ihm Γ ρ m hρ eq_refl) as (n0 & C0 & -> & eC & hn0) ; rinv ;
      destruct (ihP (Γ ,, (lzero , Nat)) (up_ren ρ) P (Sort l)) as (V0 & -> & hV0) ;
      [ apply (ren_inv_up _ _ _ _ Nat) ; assumption | reflexivity | reflexivity | ] ;
      destruct (iha Γ ρ a (P <[ zero .. ]) hρ eq_refl) as (v10 & -> & hv10) ;
      [ asimpl ; reflexivity | ] ;
      destruct (ihb (Γ ,, (lzero , Nat) ,, (l , P)) (up_ren (up_ren ρ)) b (P <[ psucc ]))
        as (v20 & -> & hv20) ;
      [ apply ren_inv_up ; apply (ren_inv_up _ _ _ _ Nat) ; assumption
      | reflexivity | unfold psucc ; asimpl ; reflexivity | ] ;
      exists (rec l V0 n0 v10 v20), (P <[ m .. ])
    end.
    split. 1: reflexivity. split. 1: (asimpl ; reflexivity). econstructor. all: eassumption.
  - (* weak head normal form of the synthesised type *)
    intros Δ m' n T' C' h ih hTC Γ ρ m hρ ->.
    destruct (ih Γ ρ m hρ eq_refl) as (n0 & T0 & -> & -> & hn0).
    destruct (red_w_nf_ren_inv _ _ _ hTC) as (C0 & -> & hC0).
    exists n0, C0. split. 1: reflexivity. split. 1: reflexivity. econstructor. all: eassumption.
Qed.

Lemma up_ren_inj ρ :
  (∀ x y, ρ x = ρ y → x = y) →
  (∀ x y, up_ren ρ x = up_ren ρ y → x = y).
Proof.
  intros hinj [| x] [| y] e. all: cbn in e. all: unfold funcomp in e. all: try discriminate.
  1: reflexivity. f_equal. apply hinj. injection e. auto.
Qed.

(** Erasure reflects the equality of injective renamings. *)
Lemma erase_ren_inj a :
  ∀ ρ b, (∀ x y, ρ x = ρ y → x = y) →
  erase (ρ ⋅ a) = erase (ρ ⋅ b) →
  erase a = erase b.
Proof.
  induction a ; intros ρ b hinj e ; destruct b ; cbn in e ; try discriminate.
  all: first [ injection e as ; subst | clear e ].
  all: repeat match goal with
    | h : ?ρ ?x = ?ρ ?y |- _ => apply hinj in h ; subst
    end.
  all: cbn.
  all: repeat match goal with
    | ih : ∀ ρ b, _ → erase (ρ ⋅ ?a) = erase (ρ ⋅ b) → erase ?a = erase b,
      h : erase (?r ⋅ ?a) = erase (?r ⋅ ?b) |- _ =>
      apply ih in h ; [ rewrite h ; clear h | eauto using up_ren_inj ]
    end.
  all: reflexivity.
Qed.

Section Strengthening.

Context `{HI : Injectivity}.

(** A reduction-free normalisable renamed term is normalised by the algorithm to the
  renaming of the result of the algorithm on the original term. *)
Lemma algo_strengthen Γ Δ ρ l q A u :
  ren_inv Γ Δ ρ →
  Δ ⊢< l > ρ ⋅ q ≡ u : ρ ⋅ A →
  Δ ⊢nf< l > u : ρ ⋅ A →
  ∃ v, Γ ⊢ q ↘nf v : A ∧ Δ ⊢ ρ ⋅ q ↘nf ρ ⋅ v : ρ ⋅ A.
Proof.
  intros hρ h hu.
  destruct (algo_complete _ _ _ _ _ h hu) as (v' & hv' & _).
  destruct (proj1 algo_ren_inv _ _ _ _ hv' Γ ρ q A hρ eq_refl eq_refl) as (v & -> & hv).
  exists v. split. all: assumption.
Qed.

(** Lemma 8.5(1) *)
Lemma strengthening_norm Γ Δ ρ l q A u :
  ren_inv Γ Δ ρ →
  Γ ⊢< l > q : A →
  Δ ⊢< l > ρ ⋅ q ≡ u : ρ ⋅ A →
  Δ ⊢nf< l > u : ρ ⋅ A →
  ∃ v, Γ ⊢nf< l > v : A ∧ Γ ⊢< l > q ≡ v : A.
Proof.
  intros hρ hq h hu.
  destruct (algo_strengthen _ _ _ _ _ _ _ hρ h hu) as (v & hv & _).
  exists v. eapply algo_sound. all: eassumption.
Qed.

(** Lemma 8.5(2) *)
Lemma strengthening_conv Γ Δ ρ l q q' A u :
  ren_inv Γ Δ ρ →
  Γ ⊢< l > q : A →
  Γ ⊢< l > q' : A →
  Δ ⊢< l > ρ ⋅ q ≡ u : ρ ⋅ A →
  Δ ⊢nf< l > u : ρ ⋅ A →
  Δ ⊢< l > ρ ⋅ q ≡ ρ ⋅ q' : ρ ⋅ A →
  Γ ⊢< l > q ≡ q' : A.
Proof.
  intros hρ hq hq' h hu hqq'.
  assert (h' : Δ ⊢< l > ρ ⋅ q' ≡ u : ρ ⋅ A).
  { eapply conv_trans. 2: exact h. apply conv_sym. assumption. }
  destruct (algo_strengthen _ _ _ _ _ _ _ hρ h hu) as (v & hv & hvΔ).
  destruct (algo_strengthen _ _ _ _ _ _ _ hρ h' hu) as (v' & hv' & hvΔ').
  destruct (algo_sound _ _ _ _ _ hq hv) as (hvnf & hqv).
  destruct (algo_sound _ _ _ _ _ hq' hv') as (hvnf' & hqv').
  destruct (algo_sound _ _ _ _ _ (validity_conv_left _ _ _ _ _ h) hvΔ) as (hvnfΔ & hqvΔ).
  destruct (algo_sound _ _ _ _ _ (validity_conv_left _ _ _ _ _ h') hvΔ') as (hvnfΔ' & hqvΔ').
  assert (e : erase (ρ ⋅ v) = erase (ρ ⋅ v')).
  { eapply long_unique. 1,2: eassumption.
    eapply conv_trans. 1: (apply conv_sym ; exact hqvΔ).
    eapply conv_trans. 1: exact hqq'. exact hqvΔ'. }
  apply erase_ren_inj in e. 2: (destruct hρ ; assumption).
  apply (erasure_conv _ _ _ _ _ hvnf hvnf') in e.
  eapply conv_trans. 1: exact hqv.
  eapply conv_trans. 1: exact e. apply conv_sym. exact hqv'.
Qed.

End Strengthening.

(** ** Injectivity of spines at all types, without unit types (Proposition 8.6) *)

(** Reduction-free normalisable terms. *)
Definition rfn Γ l t T := ∃ v, Γ ⊢< l > t ≡ v : T ∧ Γ ⊢nf< l > v : T.

(** The arguments of a spine (the immediate subterms of its eliminations which are
  neither principal arguments nor annotations) are reduction-free normalisable, at the
  types given by the typing rules. *)
Fixpoint args_rfn Γ (S : term) : Prop :=
  match S with
  | app i j A B t q => args_rfn Γ t ∧ rfn Γ i q A
  | pi1 i j A B t | pi2 i j A B t => args_rfn Γ t
  | rec l P t a b =>
    args_rfn Γ t ∧ rfn (Γ ,, (lzero , Nat)) (lsucc l) P (Sort l) ∧
    rfn Γ l a (P <[ zero .. ]) ∧ rfn (Γ ,, (lzero , Nat) ,, (l , P)) l b (P <[ psucc ])
  | _ => True
  end.

(** The arguments of a spine related to a neutral form by spine comparison are
  convertible to the ones of the neutral form, which are long normal forms. *)
Lemma spine_cmp_ne_args Γ S n :
  Γ ⊢ S ∼ne n →
  ∀ l T, Γ ⊢ne< l > n : T →
  args_rfn Γ S.
Proof.
  intros h. induction h. all: intros l0 T0 hn. all: apply ne_inv in hn. all: inversion hn. all: subst.
  all: cbn.
  - exact I.
  - split. 1: eauto.
    eexists. split. 1: eassumption. eapply nf_conv. 1: eassumption. apply conv_sym. assumption.
  - eauto.
  - eauto.
  - split. 1: eauto. split. 2: split.
    + eexists. split. all: eassumption.
    + eexists. split. 1: eassumption. eapply nf_conv. 1: eassumption.
      apply conv_zero_subst. apply conv_sym. assumption.
    + eexists. split. 1: eassumption. eapply nf_conv_ctx.
      2: (apply ctx_conv_rec ; apply conv_sym ; eassumption).
      eapply nf_conv. 1: eassumption. apply conv_psucc. apply conv_sym. assumption.
Qed.

Section SpineInjectivityAll.

Context `{HI : Injectivity}.

Lemma strengthening_rfn Γ Δ ρ l q A u :
  ren_inv Γ Δ ρ →
  Δ ⊢< l > ρ ⋅ q ≡ u : ρ ⋅ A →
  Δ ⊢nf< l > u : ρ ⋅ A →
  Γ ⊢< l > q : A →
  rfn Γ l q A.
Proof.
  intros hρ h hu hq.
  destruct (strengthening_norm _ _ _ _ _ _ _ hρ hq h hu) as (v & hv & hqv).
  exists v. split. all: assumption.
Qed.

(** Strengthening of spine comparison, by Lemma 8.5, for spines whose arguments are
  reduction-free normalisable: the annotations are compared by uniqueness of types and
  Hypothesis 2.8. *)
Lemma spine_cmp_strengthen Γ Δ ρ S :
  spine S →
  ren_inv Γ Δ ρ →
  ∀ l T S' l' T',
  Γ ⊢< l > S : T →
  Γ ⊢< l' > S' : T' →
  args_rfn Δ (ρ ⋅ S) →
  Δ ⊢ ρ ⋅ S ∼ne ρ ⋅ S' →
  Γ ⊢ S ∼ne S' ∧ args_rfn Γ S.
Proof.
  intros hS hρ. induction hS as [x | i j A B t q hS ih | i j A B t hS ih | i j A B t hS ih | k P t a b hS ih].
  all: intros l T S' l' T' hSt hS't hargs hc.
  all: destruct S'. all: cbn in hc. all: inversion hc. all: subst.
  - pose proof hρ as [hinj _].
    match goal with e : ρ _ = ρ _ |- _ => apply hinj in e end. subst.
    split. 1: constructor. exact I.
  - cbn in hargs. destruct hargs as [hargs (u & hqu & hu)].
    apply type_inv in hSt, hS't. inversion hSt. inversion hS't. subst.
    match goal with
    | hc' : Δ ⊢ ρ ⋅ t ∼ne ρ ⋅ ?t', ht : Γ ⊢< _ > t : _, ht' : Γ ⊢< _ > ?t' : _ |- _ =>
      destruct (ih _ _ _ _ _ ht ht' hargs hc') as [ihc iha] ;
      pose proof (spine_cmp_sound _ _ _ _ _ ht ihc) as htt
    end.
    match goal with ht' : Γ ⊢< _ > _ : Pi _ _ ?A' ?B' |- _ =>
      pose proof (type_unique _ _ _ _ _ (validity_conv_right _ _ _ _ _ htt) ht') as hPi
    end.
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPi) as (_ & _ & hAA & hBB).
    split.
    + constructor. 1,2,3: assumption.
      eapply strengthening_conv. 1: exact hρ. 1: assumption. 3: exact hu.
      * eapply type_conv. 1: eassumption. apply conv_sym. assumption.
      * exact hqu.
      * assumption.
    + split. 1: assumption.
      eapply strengthening_rfn. 1: exact hρ. 1: exact hqu. 1: exact hu. assumption.
  - cbn in hargs.
    apply type_inv in hSt, hS't. inversion hSt. inversion hS't. subst.
    match goal with
    | hc' : Δ ⊢ ρ ⋅ t ∼ne ρ ⋅ ?t', ht : Γ ⊢< _ > t : _, ht' : Γ ⊢< _ > ?t' : _ |- _ =>
      destruct (ih _ _ _ _ _ ht ht' hargs hc') as [ihc iha] ;
      pose proof (spine_cmp_sound _ _ _ _ _ ht ihc) as htt
    end.
    match goal with ht' : Γ ⊢< _ > _ : Sigma _ _ ?A' ?B' |- _ =>
      pose proof (type_unique _ _ _ _ _ (validity_conv_right _ _ _ _ _ htt) ht') as hSig
    end.
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (_ & _ & hAA & hBB).
    split. 2: assumption. constructor. all: assumption.
  - cbn in hargs.
    apply type_inv in hSt, hS't. inversion hSt. inversion hS't. subst.
    match goal with
    | hc' : Δ ⊢ ρ ⋅ t ∼ne ρ ⋅ ?t', ht : Γ ⊢< _ > t : _, ht' : Γ ⊢< _ > ?t' : _ |- _ =>
      destruct (ih _ _ _ _ _ ht ht' hargs hc') as [ihc iha] ;
      pose proof (spine_cmp_sound _ _ _ _ _ ht ihc) as htt
    end.
    match goal with ht' : Γ ⊢< _ > _ : Sigma _ _ ?A' ?B' |- _ =>
      pose proof (type_unique _ _ _ _ _ (validity_conv_right _ _ _ _ _ htt) ht') as hSig
    end.
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (_ & _ & hAA & hBB).
    split. 2: assumption. constructor. all: assumption.
  - cbn in hargs. destruct hargs as (hargs & (uP & hPu & huP) & (ua & hau & hua) & (ub & hbu & hub)).
    apply type_inv in hSt, hS't. inversion hSt. inversion hS't. subst.
    match goal with
    | hc' : Δ ⊢ ρ ⋅ t ∼ne ρ ⋅ ?t', ht : Γ ⊢< _ > t : _, ht' : Γ ⊢< _ > ?t' : _ |- _ =>
      destruct (ih _ _ _ _ _ ht ht' hargs hc') as [ihc iha]
    end.
    pose proof (ren_inv_up _ _ _ lzero Nat hρ) as hρ1. cbn in hρ1.
    match goal with h : _ ,, (?k , P) ⊢< _ > b : _ |- _ => pose proof (ren_inv_up _ _ _ k P hρ1) as hρ2 end.
    assert (e1 : (upRen_term_term ρ ⋅ P) <[ zero .. ] = ρ ⋅ (P <[ zero .. ])) by (asimpl ; reflexivity).
    assert (e2 : (upRen_term_term ρ ⋅ P) <[ psucc ] = upRen_term_term (upRen_term_term ρ) ⋅ (P <[ psucc ])).
    { unfold psucc. asimpl. reflexivity. }
    rewrite e1 in hau, hua. rewrite e2 in hbu, hub.
    match goal with
    | h : Δ ,, _ ⊢< _ > _ ⋅ P ≡ _ ⋅ _ : _ |- _ => rename h into hP
    end.
    match goal with
    | h : Δ ⊢< _ > ρ ⋅ a ≡ ρ ⋅ _ : _ |- _ => rename h into ha
    end.
    match goal with
    | h : Δ ,, _ ,, _ ⊢< _ > _ ⋅ b ≡ _ ⋅ _ : _ |- _ => rename h into hb
    end.
    match type of P_Wt with _ ⊢< ?k > _ : ?U =>
      assert (hPP : Γ ,, (lzero , Nat) ⊢< k > P ≡ S'1 : U) end.
    { eapply strengthening_conv with (A := Sort _).
      1: exact hρ1. 1: exact P_Wt. 1: exact P_Wt0. 1: exact hPu. 1: exact huP. exact hP. }
    rewrite e1 in ha. rewrite e2 in hb.
    split. 1: constructor. 1,2: assumption.
    + eapply strengthening_conv. 1: exact hρ. 1: exact a_Wt. 2: exact hau. 2: exact hua. 2: exact ha.
      eapply type_conv. 1: exact a_Wt0. apply conv_zero_subst. apply conv_sym. exact hPP.
    + eapply strengthening_conv. 1: exact hρ2. 1: exact b_Wt. 2: exact hbu. 2: exact hub. 2: exact hb.
      eapply conv_in_ctx_ty. 1: (apply ctx_conv_rec ; apply conv_sym ; exact hPP).
      eapply type_conv. 1: exact b_Wt0. apply conv_psucc. apply conv_sym. exact hPP.
    + split. 1: assumption. split. 2: split.
      * eapply strengthening_rfn with (A := Sort _). 1: exact hρ1. 1: exact hPu. 1: exact huP. assumption.
      * eapply strengthening_rfn. 1: exact hρ. 1: exact hau. 1: exact hua. assumption.
      * eapply strengthening_rfn. 1: exact hρ2. 1: exact hbu. 1: exact hub. assumption.
Qed.

Lemma spine_ren ρ t :
  spine t →
  spine (ρ ⋅ t).
Proof.
  intros h. induction h in ρ |- *. all: cbn. all: constructor. all: auto.
Qed.

(** Proposition 8.6, with the arguments of [S] reduction-free normalisable. By
  induction on the long normal form of [S]. *)
Lemma spine_injectivity_all_gen :
  unit_on = false →
  ∀ Γ l u T, Γ ⊢nf< l > u : T →
  ∀ S S', spine S → spine S' →
  Γ ⊢< l > S ≡ S' : T →
  Γ ⊢< l > S ≡ u : T →
  Γ ⊢ S ∼ne S' ∧ args_rfn Γ S.
Proof.
  intros hon Γ l u T h.
  induction h as [Γ k hΓ | Γ i j A B hA ihA hB ihB | Γ i j A B hA ihA hB ihB | Γ k hu hΓ | Γ hΓ
    | Γ k hu hΓ | Γ hΓ | Γ v hv ih | Γ i j A B v hA hB hv ih | Γ i j A B v1 v2 hA hB hv1 ih1 hv2 ih2
    | Γ k n T hn hT | Γ k v T T' hv ih hTT'].
  all: intros S0 S0' hS hS' hSS' hSu.
  (* canonical types: not convertible to a spine *)
  1-3,5: exfalso ; eapply spine_canonical_conv ; [ exact hSu | exact hS | constructor ].
  (* no unit types *)
  1,2: congruence.
  (* zero and successors: not convertible to a spine *)
  - exfalso. destruct (zero_whnf _ _ hSu) as [hred _].
    pose proof (whnf_refl _ _ (wnf_spine _ hS) hred). subst. inversion hS.
  - exfalso. destruct (succ_whnf _ _ _ hSu) as (s & [hred _] & _).
    pose proof (whnf_refl _ _ (wnf_spine _ hS) hred). subst. inversion hS.
  (* abstractions: apply to a fresh variable, and strengthen *)
  - pose proof (ebody_conv _ _ _ _ _ _ _ hSS') as h1.
    pose proof (ebody_conv _ _ _ _ _ _ _ hSu) as h2.
    assert (h3 : Γ ,, (i , A) ⊢< j > ebody i j A B S0 ≡ v : B).
    { eapply conv_trans. 1: exact h2. eapply pred_beta_star_conv.
      - eapply validity_conv_right. exact h2.
      - apply rt_step. apply ebody_lam. }
    destruct (ih (ebody i j A B S0) (ebody i j A B S0')) as [hc hargs].
    1,2: (constructor ; apply spine_ren ; assumption).
    1,2: assumption.
    unfold ebody in hc, hargs. cbn in hargs. destruct hargs as [hargs _].
    inversion hc. subst.
    eapply spine_cmp_strengthen.
    1: exact hS. 1: apply ren_inv_S.
    1: (eapply validity_conv_left ; exact hSS').
    1: (eapply validity_conv_right ; exact hSS').
    1: exact hargs. assumption.
  (* pairs: take the first projections *)
  - assert (hp : ∀ t t', Γ ⊢< lmax i j > t ≡ t' : Sigma i j A B →
      Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A B t' : A).
    { intros t t' htt'. econstructor.
      - exact hA.
      - apply conv_refl. exact hA.
      - apply conv_refl. exact hB.
      - exact htt'. }
    assert (h3 : Γ ⊢< i > pi1 i j A B S0 ≡ v1 : A).
    { eapply conv_trans. 1: exact (hp _ _ hSu).
      eapply pred_beta_star_conv. 2: (apply rt_step ; constructor ; apply pred_beta_refl).
      eapply validity_conv_right. exact (hp _ _ hSu). }
    destruct (ih1 (pi1 i j A B S0) (pi1 i j A B S0')) as [hc hargs].
    1,2: (constructor ; assumption).
    1: (apply hp ; exact hSS').
    1: exact h3.
    inversion hc. subst. split. 1: assumption. exact hargs.
  (* neutral forms: non-negative types *)
  - assert (hnn : ∀ h, ¬ neg Γ T h).
    { eapply pos_or_spine_nonneg. 2: exact hT. apply conv_refl.
      eapply validity_ty_ty. eapply validity_conv_left. exact hSu. }
    split. 1: (eapply spine_injectivity ; eassumption).
    destruct (spine_whnf _ _ _ _ _ hnn hSu (ne_spine _ _ _ _ hn)) as (s & [hred _] & hsn).
    pose proof (whnf_refl _ _ (wnf_spine _ hS) hred). subst.
    eapply spine_cmp_ne_args. 2: exact hn.
    apply head_cmp_spine_cmp. 1: exact hS. exact hsn.
  (* conversion *)
  - apply ih. 1,2: assumption.
    all: eapply conv_conv. 1,3: eassumption. all: apply conv_sym. all: exact hTT'.
Qed.

(** Proposition 8.6 *)
Theorem spine_injectivity_all Γ l T S S' u :
  unit_on = false →
  spine S →
  spine S' →
  Γ ⊢< l > S ≡ S' : T →
  Γ ⊢< l > S ≡ u : T →
  Γ ⊢nf< l > u : T →
  Γ ⊢ S ∼ne S'.
Proof.
  intros hon hS hS' h hSu hu.
  eapply spine_injectivity_all_gen. all: eassumption.
Qed.

End SpineInjectivityAll.

End Make.
