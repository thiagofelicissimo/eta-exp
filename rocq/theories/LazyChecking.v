(** * Lazy conversion checking (Section 8)

  The results of Section 8 about the conversion checkers of proof assistants: the
  failure of the injectivity of spines at all types with unit types (Section 8.3), and,
  in the variant without unit types ([unit_on = false], UnitTypes.v), weak head
  normalisation (Theorem 8.3) and the injectivity of spines at all types (Lemma 8.4 and
  Proposition 8.5). The checkers themselves are not formalised. *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require Completeness.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export CompletenessL := Completeness.Make L U.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Injectivity of spines fails at unit types (Section 8.3)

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

(** ** Weak head normalisation without unit types (Theorem 8.3) *)

(** A term is weak head normalising if it has a weak head normal form
  (Definition 8.2). *)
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

(** The claim in the proof of Theorem 8.3: without unit types, a term with a derivation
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

(** Theorem 8.3 *)
Theorem whn_no_unit `{HI : Injectivity} Γ l t T :
  unit_on = false →
  rfn Γ l t T →
  whn t.
Proof.
  intros hoff (u & hu & h).
  destruct (algo_complete _ _ _ _ _ h hu) as (v & hv & _).
  eapply (proj1 (algo_whn hoff)). eassumption.
Qed.

(** ** Algorithm derivations and renamings, used in the proof of Proposition 8.5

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


(** ** Injectivity of spines at all types, without unit types (Proposition 8.5) *)

Section SpineInjectivityAll.

Context `{HI : Injectivity}.

(** Two terms convertible to long normal forms equal up to erasure are convertible. *)
Lemma nf_erase_conv Γ l t t' v v' T :
  Γ ⊢< l > t ≡ v : T →
  Γ ⊢< l > t' ≡ v' : T →
  Γ ⊢nf< l > v : T →
  Γ ⊢nf< l > v' : T →
  erase v = erase v' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros htv htv' hv hv' e.
  eapply conv_trans. 1: exact htv.
  eapply conv_trans. 1: (eapply erase_nf ; eassumption).
  apply conv_sym. exact htv'.
Qed.

(** Lemma 8.4: neutral normalisation is injective up to erasure, that is, spines whose
  neutral normal forms are equal up to erasure are related by spine comparison. *)
Lemma algo_ne_inj Γ m :
  ∀ n T m' n' T' l U l' U',
  Γ ⊢ m ↘ne n : T →
  Γ ⊢ m' ↘ne n' : T' →
  Γ ⊢< l > m : U →
  Γ ⊢< l' > m' : U' →
  erase n = erase n' →
  Γ ⊢ m ∼ne m'.
Proof.
  induction m in Γ |- *.
  all: intros N T M' N' T' lv U lv' U' h h' hm hm' e.
  all: inversion h ; subst.
  all: inversion h' ; subst.
  all: cbn in e ; try discriminate.
  all: injection e as ; subst.
  - constructor.
  - (* application *)
    rename H8 into hp, H9 into hq, H into hp', H0 into hq'.
    apply type_inv in hm, hm'. inversion hm. inversion hm'. subst.
    inversion hp as [? ? ? T1 ? h1 _]. inversion hp' as [? ? ? T2 ? h2 _]. subst.
    pose proof (IHm3 _ _ _ _ _ _ _ _ _ _ h1 h2 t_Wt t_Wt0 H1) as ih.
    destruct (sound_ne_retype _ _ _ _ _ _ ((proj2 (proj2 (proj2 algo_sound_gen))) _ _ _ _ hp _ _ t_Wt) t_Wt) as (hC & _).
    destruct (sound_ne_retype _ _ _ _ _ _ ((proj2 (proj2 (proj2 algo_sound_gen))) _ _ _ _ hp' _ _ t_Wt0) t_Wt0) as (hC' & _).
    apply pi_inj in hC as (-> & -> & hA & _). apply pi_inj in hC' as (-> & -> & hA' & _).
    pose proof (spine_cmp_sound _ _ _ _ _ t_Wt ih) as hmm.
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm) t_Wt0) as (hPi & _).
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPi) as (<- & <- & hAA & hBB).
    constructor. 1-3: assumption.
    destruct (algo_sound _ _ _ _ _ (type_conv _ _ _ _ _ u_Wt (conv_sym _ _ _ _ _ hA)) hq) as (hv & huv).
    assert (hq0 : Γ ⊢< l > q : A0).
    { eapply type_conv. 1: exact u_Wt0. apply conv_sym. exact hA'. }
    destruct (algo_sound _ _ _ _ _ hq0 hq') as (hv' & huv').
    assert (hAA0 : Γ ⊢< lsucc l > A ≡ A0 : Sort l).
    { eapply conv_trans. 1: exact hA. eapply conv_trans. 1: exact hAA. apply conv_sym. exact hA'. }
    eapply conv_conv. 2: exact hA.
    refine (nf_erase_conv _ _ _ _ _ _ _ huv _ hv _ H2).
    + eapply conv_conv. 1: exact huv'. apply conv_sym. exact hAA0.
    + eapply nf_conv. 1: exact hv'. apply conv_sym. exact hAA0.
  - (* first projection *)
    apply type_inv in hm, hm'. inversion hm. inversion hm'. subst.
    inversion H7 as [? ? ? T1 ? h1 _]. inversion H as [? ? ? T2 ? h2 _]. subst.
    pose proof (IHm3 _ _ _ _ _ _ _ _ _ _ h1 h2 t_Wt t_Wt0 H0) as ih.
    pose proof (spine_cmp_sound _ _ _ _ _ t_Wt ih) as hmm.
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm) t_Wt0) as (hSig & _).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (<- & <- & hAA & hBB).
    constructor. all: assumption.
  - (* second projection *)
    apply type_inv in hm, hm'. inversion hm. inversion hm'. subst.
    inversion H7 as [? ? ? T1 ? h1 _]. inversion H as [? ? ? T2 ? h2 _]. subst.
    pose proof (IHm3 _ _ _ _ _ _ _ _ _ _ h1 h2 t_Wt t_Wt0 H0) as ih.
    pose proof (spine_cmp_sound _ _ _ _ _ t_Wt ih) as hmm.
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm) t_Wt0) as (hSig & _).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (<- & <- & hAA & hBB).
    constructor. all: assumption.
  - (* recursor *)
    apply type_inv in hm, hm'. inversion hm. inversion hm'. subst.
    inversion H7 as [? ? ? T1 ? h1 _]. inversion H as [? ? ? T2 ? h2 _]. subst.
    pose proof (IHm2 _ _ _ _ _ _ _ _ _ _ h1 h2 t_Wt t_Wt0 H5) as ih.
    destruct (algo_sound _ _ _ _ _ P_Wt H8) as (hV & hPV).
    destruct (algo_sound _ _ _ _ _ P_Wt0 H0) as (hV0 & hPV0).
    pose proof (nf_erase_conv _ _ _ _ _ _ _ hPV hPV0 hV hV0 H4) as hPP.
    constructor. 1,2: assumption.
    + destruct (algo_sound _ _ _ _ _ a_Wt H9) as (hv1 & hav1).
      destruct (algo_sound _ _ _ _ _ a_Wt0 H1) as (hv0 & hav0).
      assert (hz : Γ ⊢< lsucc l0 > P <[ zero .. ] ≡ m1 <[ zero .. ] : Sort l0).
      { apply conv_zero_subst. apply conv_sym. exact hPP. }
      refine (nf_erase_conv _ _ _ _ _ _ _ hav1 _ hv1 _ H6).
      * eapply conv_conv. 1: exact hav0. exact hz.
      * eapply nf_conv. 1: exact hv0. exact hz.
    + destruct (algo_sound _ _ _ _ _ b_Wt H10) as (hv2 & hbv2).
      destruct (algo_sound _ _ _ _ _ b_Wt0 H2) as (hv3 & hbv3).
      assert (hctx : ⊢ Γ ,, (lzero , Nat) ,, (l0 , P) ≡ Γ ,, (lzero , Nat) ,, (l0 , m1)).
      { apply ctx_conv_rec. apply conv_sym. exact hPP. }
      assert (hs : Γ ,, (lzero , Nat) ,, (l0 , P) ⊢< lsucc l0 > P <[ psucc ] ≡ m1 <[ psucc ] : Sort l0).
      { apply conv_psucc. apply conv_sym. exact hPP. }
      refine (nf_erase_conv _ _ _ _ _ _ _ hbv2 _ hv2 _ H11).
      * eapply conv_in_ctx_conv. 1: exact hctx. eapply conv_conv. 1: exact hbv3. exact hs.
      * eapply nf_conv_ctx. 2: exact hctx. eapply nf_conv. 1: exact hv3. exact hs.
Qed.

Lemma spine_ren ρ t :
  spine t →
  spine (ρ ⋅ t).
Proof.
  intros h. induction h in ρ |- *. all: cbn. all: constructor. all: auto.
Qed.

(** A spine is its own weak head normal form. *)
Ltac spine_whnf_contra :=
  match goal with
  | hs : spine ?t, hr : ?t ↘w _ |- _ =>
    let hr1 := fresh "hr" in
    destruct hr as [hr1 _] ;
    pose proof (whnf_refl _ _ (wnf_spine _ hs) hr1) ; subst ; inversion hs
  end.

(** The claim in the proof of Proposition 8.5: without unit types, the algorithm
  normalises a spine through the normalisation of the spine itself as a neutral term, so
  that two spines normalised to the same result up to erasure have neutral normal forms
  equal up to erasure. *)
Lemma algo_spine_ne :
  unit_on = false →
  (∀ Γ t v T, Γ ⊢ t ↘nf v : T →
    ∀ t' v', spine t → spine t' → Γ ⊢ t' ↘nf v' : T → erase v = erase v' →
    ∃ n T0 n' T0', Γ ⊢ t ↘ne n : T0 ∧ Γ ⊢ t' ↘ne n' : T0' ∧ erase n = erase n') ∧
  (∀ Γ t v C, Γ ⊢ t ↘nfw v : C →
    ∀ t' v', spine t → spine t' → Γ ⊢ t' ↘nfw v' : C → erase v = erase v' →
    ∃ n T0 n' T0', Γ ⊢ t ↘ne n : T0 ∧ Γ ⊢ t' ↘ne n' : T0' ∧ erase n = erase n') ∧
  (∀ Γ m n T, Γ ⊢ m ↘ne n : T → True) ∧
  (∀ Γ m n C, Γ ⊢ m ↘new n : C → True).
Proof.
  intros hon. apply algo_mutind.
  all: try solve [ intros ; exact I ].
  (* unit types *)
  all: try solve [ intros ; congruence ].
  (* introductions and canonical types: a spine is its own weak head normal form *)
  all: try solve [ intros ; spine_whnf_contra ].
  - (* weak head normal form of the type *)
    intros Γ t v T C hTC hw ih t' v' hs hs' h' e.
    inversion h' as [? ? ? ? C' hTC' hw']. subst.
    pose proof (red_w_nf_det _ _ _ hTC hTC') as <-.
    eapply ih. all: eassumption.
  - (* Π *)
    intros Γ i j A B t v h ih t' v' hs hs' h' e.
    inversion h' ; subst.
    2: match goal with hp : pos_or_spine (Pi _ _ _ _) |- _ => inversion hp ; subst end.
    2: match goal with hp : spine (Pi _ _ _ _) |- _ => inversion hp end.
    cbn in e. injection e as e.
    destruct (ih _ _ (spine_app _ _ _ _ _ _ (spine_ren _ _ hs))
      (spine_app _ _ _ _ _ _ (spine_ren _ _ hs')) ltac:(eassumption) e)
      as (n & T0 & n' & T0' & hn & hn' & en).
    inversion hn ; subst. inversion hn' ; subst.
    match goal with
    | h1 : _ ⊢ S ⋅ t ↘new _ : _, h2 : _ ⊢ S ⋅ t' ↘new _ : _ |- _ =>
      inversion h1 as [? ? ? T1 ? h1' _] ; inversion h2 as [? ? ? T2 ? h2' _] ; subst
    end.
    destruct ((proj1 (proj2 (proj2 algo_ren_inv))) _ _ _ _ h1' Γ S t (ren_inv_S _ _ _) eq_refl)
      as (k0 & U0 & -> & _ & hk0).
    destruct ((proj1 (proj2 (proj2 algo_ren_inv))) _ _ _ _ h2' Γ S t' (ren_inv_S _ _ _) eq_refl)
      as (k0' & U0' & -> & _ & hk0').
    cbn in en. injection en as en _.
    apply erase_ren_inj in en. 2: (intros x y exy ; injection exy ; auto).
    exists k0, U0, k0', U0'. auto.
  - (* Σ *)
    intros Γ i j A B t v1 v2 h1 ih1 h2 ih2 t' v' hs hs' h' e.
    inversion h' ; subst.
    2: match goal with hp : pos_or_spine (Sigma _ _ _ _) |- _ => inversion hp ; subst end.
    2: match goal with hp : spine (Sigma _ _ _ _) |- _ => inversion hp end.
    cbn in e. injection e as e _.
    destruct (ih1 _ _ (spine_pi1 _ _ _ _ _ hs) (spine_pi1 _ _ _ _ _ hs')
      ltac:(eassumption) e) as (n & T0 & n' & T0' & hn & hn' & en).
    inversion hn ; subst. inversion hn' ; subst.
    match goal with
    | h1 : _ ⊢ t ↘new _ : _, h2 : _ ⊢ t' ↘new _ : _ |- _ =>
      inversion h1 as [? ? ? T1 ? h1' _] ; inversion h2 as [? ? ? T2 ? h2' _] ; subst
    end.
    cbn in en. injection en as en.
    exists n0, T1, n, T2. split. 1: exact h1'. split. 1: exact h2'. exact en.
  - (* neutral *)
    intros Γ t s n C T hC hts hn _ t' v' hs hs' h' e.
    destruct hts as [hts _]. pose proof (whnf_refl _ _ (wnf_spine _ hs) hts). subst.
    inversion h' ; subst.
    all: try solve [ spine_whnf_contra ].
    all: try solve [ inversion hC ; subst ; match goal with hp : spine _ |- _ => inversion hp end ].
    all: try congruence.
    match goal with hr : t' ↘w _ |- _ => destruct hr as [hr _] ;
      pose proof (whnf_refl _ _ (wnf_spine _ hs') hr) ; subst end.
    do 4 eexists. split. 2: split. all: eassumption.
Qed.

(** Proposition 8.5 *)
Theorem spine_injectivity_all Γ l T S S' :
  unit_on = false →
  spine S →
  spine S' →
  Γ ⊢< l > S ≡ S' : T →
  rfn Γ l S T →
  Γ ⊢ S ∼ne S'.
Proof.
  intros hon hS hS' h (u & hu & hSu).
  destruct (algo_complete _ _ _ _ _ hSu hu) as (v & hv & ev).
  assert (hS'u : Γ ⊢< l > S' ≡ u : T).
  { eapply conv_trans. 2: exact hSu. apply conv_sym. exact h. }
  destruct (algo_complete _ _ _ _ _ hS'u hu) as (v' & hv' & ev').
  destruct ((proj1 (algo_spine_ne hon)) _ _ _ _ hv _ _ hS hS' hv' ltac:(congruence))
    as (n & T0 & n' & T0' & hn & hn' & en).
  eapply algo_ne_inj. 1,2: eassumption. 3: exact en.
  - eapply validity_conv_left. exact h.
  - eapply validity_conv_right. exact h.
Qed.

End SpineInjectivityAll.

End Make.
