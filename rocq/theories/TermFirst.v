(** * The term-first checker (Section 8.2, Definition 8.4, Figures 5 and 6)

  Lazy types and their forcing, the term-first checker, its soundness (Section 8), and
  its completeness (Theorem 8.10), as for the algorithm (Theorem 4.7), assuming that
  every reduction-free normalisable term is weak head normalising, which holds without
  unit types (Theorem 8.9). *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require TypeFirst.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export TypeFirstL := TypeFirst.Make L U.

Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Weak head reduction and renamings *)

Lemma whne_ren ρ t :
  whne t →
  whne (ρ ⋅ t).
Proof.
  intros h. induction h in ρ |- *. all: cbn. all: constructor. all: auto.
Qed.

Lemma red_w_eq t u u' :
  t →w u →
  u = u' →
  t →w u'.
Proof.
  intros h ->. assumption.
Qed.

Lemma red_w_ren ρ t u :
  t →w u →
  ρ ⋅ t →w ρ ⋅ u.
Proof.
  intros h. induction h in ρ |- *. all: cbn.
  all: try solve [ constructor ; auto ].
  all: eapply red_w_eq ; [ constructor | asimpl ; reflexivity ].
Qed.

Lemma whnf_ren ρ t :
  whnf t →
  whnf (ρ ⋅ t).
Proof.
  intros h. destruct h as [C hC | | | | | | t hs]. all: cbn.
  all: first [ apply whnf_ne ; apply whne_ren ; assumption
    | destruct hC ; cbn ; apply whnf_can ; constructor
    | apply whnf_lam | apply whnf_pair | apply whnf_star | apply whnf_zero | apply whnf_succ ].
Qed.

Lemma red_w_nf_ren ρ t u :
  t ↘w u →
  ρ ⋅ t ↘w ρ ⋅ u.
Proof.
  intros [h hu]. split. 2: (apply whnf_ren ; assumption).
  clear hu. induction h.
  - apply rt_step. apply red_w_ren. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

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

Lemma whne_ren_inv ρ t :
  whne (ρ ⋅ t) →
  whne t.
Proof.
  induction t in ρ |- *. all: cbn. all: intros h. all: inversion h ; subst.
  all: constructor. all: eauto.
Qed.

Lemma whnf_ren_inv ρ t :
  whnf (ρ ⋅ t) →
  whnf t.
Proof.
  intros h. destruct t. all: cbn in h.
  all: try solve [ eauto using whne, canonical ].
  all: apply whnf_ne ; apply (whne_ren_inv ρ) ; cbn.
  all: inversion h ; subst.
  all: first [ assumption | match goal with hc : canonical _ |- _ => inversion hc end ].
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

(** ** Lazy types (Definition 8.3)

  [LPi1 L], [LPi2 L u], [LSig1 L] and [LSig2 L u] are the lazy types [Π₁(L)], [Π₂(L,u)],
  [Σ₁(L)] and [Σ₂(L,u)]. Forcing is a relation: [force L T] states that the forced type of
  [L] is [T]. *)

Inductive ltype : Type :=
| LT (T : term)
| LPi1 (L : ltype)
| LPi2 (L : ltype) (u : term)
| LSig1 (L : ltype)
| LSig2 (L : ltype) (u : term).

Inductive force : ltype → term → Prop :=
| force_T T :
    force (LT T) T
| force_pi1 L F i j A B :
    force L F →
    F ↘w Pi i j A B →
    force (LPi1 L) A
| force_pi2 L F i j A B u :
    force L F →
    F ↘w Pi i j A B →
    force (LPi2 L u) (B <[ u .. ])
| force_sig1 L F i j A B :
    force L F →
    F ↘w Sigma i j A B →
    force (LSig1 L) A
| force_sig2 L F i j A B u :
    force L F →
    F ↘w Sigma i j A B →
    force (LSig2 L u) (B <[ u .. ]).

(** Forcing is deterministic, since whnfs are unique. *)
Lemma force_det L T T' :
  force L T →
  force L T' →
  T = T'.
Proof.
  intros h. induction h in T' |- *. all: intros h' ; inversion h' ; subst.
  all: try reflexivity.
  all: match goal with
    | ih : ∀ T', force ?L T' → _ = T', h1 : force ?L _ |- _ =>
      pose proof (ih _ h1) ; subst
    end.
  all: match goal with
    | h1 : ?F ↘w _, h2 : ?F ↘w _ |- _ =>
      pose proof (red_w_nf_det _ _ _ h1 h2) as e ; try discriminate e ; injection e as ; subst
    end.
  all: reflexivity.
Qed.

(** Renaming of lazy types, and contexts of lazy types *)

Fixpoint lren (ρ : nat → nat) (L : ltype) : ltype :=
  match L with
  | LT T => LT (ρ ⋅ T)
  | LPi1 L => LPi1 (lren ρ L)
  | LPi2 L u => LPi2 (lren ρ L) (ρ ⋅ u)
  | LSig1 L => LSig1 (lren ρ L)
  | LSig2 L u => LSig2 (lren ρ L) (ρ ⋅ u)
  end.

(** Contexts of lazy types, whose entries record their level, as in contexts. *)
Definition lctx := list (level * ltype).

(** [lvar Ξ x l L]: the variable [x] has the lazy type [L], at level [l], in [Ξ]. *)
Inductive lvar : lctx → nat → level → ltype → Prop :=
| lvar_O Ξ l L : lvar ((l , L) :: Ξ) 0 l (lren S L)
| lvar_S Ξ l L d x : lvar Ξ x l L → lvar (d :: Ξ) (S x) l (lren S L).

(** *** Forcing and renamings *)

Lemma ren_subst1 ρ B u :
  (up_ren ρ ⋅ B) <[ (ρ ⋅ u) .. ] = ρ ⋅ (B <[ u .. ]).
Proof.
  asimpl. reflexivity.
Qed.

Lemma force_ren ρ L T :
  force L T →
  force (lren ρ L) (ρ ⋅ T).
Proof.
  intros h. induction h. all: cbn.
  - constructor.
  - eapply force_pi1. 1: eauto. eapply (red_w_nf_ren ρ) in H. exact H.
  - rewrite <- ren_subst1. eapply force_pi2. 1: eauto. eapply (red_w_nf_ren ρ) in H. exact H.
  - eapply force_sig1. 1: eauto. eapply (red_w_nf_ren ρ) in H. exact H.
  - rewrite <- ren_subst1. eapply force_sig2. 1: eauto. eapply (red_w_nf_ren ρ) in H. exact H.
Qed.

(** The forced type of [Π₂(L, x)], under the binder [x], is the codomain itself. *)
Lemma force_pi2_var L T i j A B :
  force L T →
  T ↘w Pi i j A B →
  force (LPi2 (lren S L) (var 0)) B.
Proof.
  intros hL hT. rewrite <- (ren_up_subst_var0 B).
  eapply force_pi2. 1: (apply force_ren ; eassumption).
  apply (red_w_nf_ren S) in hT. exact hT.
Qed.

(** ** The checker (Figures 5 and 6)

  [Ξ ⊩ t ≈ t' : L] means that the term-first checker accepts [t] and [t'] at the lazy
  type [L], in the context of lazy types [Ξ], and [Ξ ⊩ S ≈ne S' : L] that it accepts the
  whnes [S] and [S'], synthesising the lazy type [L] from [S]. A whne compared to an
  abstraction or a pair is η-expanded along the annotations of the latter. In the rules
  for abstractions, the fresh variable is [var 0], and the terms are weakened. *)

Reserved Notation "Ξ ⊩ t ≈ u : L" (at level 50, t, u, L at next level).
Reserved Notation "Ξ ⊩ t ≈ne u : L" (at level 50, t, u, L at next level).

Inductive lz : lctx → term → term → ltype → Prop :=
| lz_lam Ξ L t t' i j A B m i' j' A' B' m' :
    t ↘w lam i j A B m →
    t' ↘w lam i' j' A' B' m' →
    ((i , LPi1 L) :: Ξ) ⊩ m ≈ m' : LPi2 (lren S L) (var 0) →
    Ξ ⊩ t ≈ t' : L
| lz_lam_ne Ξ L t t' i j A B m s' :
    t ↘w lam i j A B m →
    t' ↘w s' →
    whne s' →
    ((i , LPi1 L) :: Ξ) ⊩ m ≈ app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ s') (var 0) : LPi2 (lren S L) (var 0) →
    Ξ ⊩ t ≈ t' : L
| lz_ne_lam Ξ L t t' s i' j' A' B' m' :
    t ↘w s →
    whne s →
    t' ↘w lam i' j' A' B' m' →
    ((i' , LPi1 L) :: Ξ) ⊩ app i' j' (S ⋅ A') (up_ren S ⋅ B') (S ⋅ s) (var 0) ≈ m' : LPi2 (lren S L) (var 0) →
    Ξ ⊩ t ≈ t' : L
| lz_pair Ξ L t t' i j A B m1 m2 i' j' A' B' m1' m2' :
    t ↘w pair i j A B m1 m2 →
    t' ↘w pair i' j' A' B' m1' m2' →
    Ξ ⊩ m1 ≈ m1' : LSig1 L →
    Ξ ⊩ m2 ≈ m2' : LSig2 L (pi1 i j A B t) →
    Ξ ⊩ t ≈ t' : L
| lz_pair_ne Ξ L t t' i j A B m1 m2 s' :
    t ↘w pair i j A B m1 m2 →
    t' ↘w s' →
    whne s' →
    Ξ ⊩ m1 ≈ pi1 i j A B s' : LSig1 L →
    Ξ ⊩ m2 ≈ pi2 i j A B s' : LSig2 L (pi1 i j A B t) →
    Ξ ⊩ t ≈ t' : L
| lz_ne_pair Ξ L t t' s i' j' A' B' m1' m2' :
    t ↘w s →
    whne s →
    t' ↘w pair i' j' A' B' m1' m2' →
    Ξ ⊩ pi1 i' j' A' B' s ≈ m1' : LSig1 L →
    Ξ ⊩ pi2 i' j' A' B' s ≈ m2' : LSig2 L (pi1 i' j' A' B' t) →
    Ξ ⊩ t ≈ t' : L
| lz_star Ξ L t t' k k' :
    unit_on = true →
    t ↘w star k →
    t' ↘w star k' →
    Ξ ⊩ t ≈ t' : L
| lz_star_ne Ξ L t t' k s' :
    unit_on = true →
    t ↘w star k →
    t' ↘w s' →
    whne s' →
    Ξ ⊩ t ≈ t' : L
| lz_ne_star Ξ L t t' s k' :
    unit_on = true →
    t ↘w s →
    whne s →
    t' ↘w star k' →
    Ξ ⊩ t ≈ t' : L
| lz_zero Ξ L t t' :
    t ↘w zero →
    t' ↘w zero →
    Ξ ⊩ t ≈ t' : L
| lz_succ Ξ L t t' m m' :
    t ↘w succ m →
    t' ↘w succ m' →
    Ξ ⊩ m ≈ m' : LT Nat →
    Ξ ⊩ t ≈ t' : L
| lz_sort Ξ L t t' k :
    t ↘w Sort k →
    t' ↘w Sort k →
    Ξ ⊩ t ≈ t' : L
| lz_unit_ty Ξ L t t' k :
    unit_on = true →
    t ↘w Unit k →
    t' ↘w Unit k →
    Ξ ⊩ t ≈ t' : L
| lz_nat Ξ L t t' :
    t ↘w Nat →
    t' ↘w Nat →
    Ξ ⊩ t ≈ t' : L
| lz_pi_ty Ξ L t t' i j A B A' B' :
    t ↘w Pi i j A B →
    t' ↘w Pi i j A' B' →
    Ξ ⊩ A ≈ A' : LT (Sort i) →
    ((i , LT A) :: Ξ) ⊩ B ≈ B' : LT (Sort j) →
    Ξ ⊩ t ≈ t' : L
| lz_sigma_ty Ξ L t t' i j A B A' B' :
    t ↘w Sigma i j A B →
    t' ↘w Sigma i j A' B' →
    Ξ ⊩ A ≈ A' : LT (Sort i) →
    ((i , LT A) :: Ξ) ⊩ B ≈ B' : LT (Sort j) →
    Ξ ⊩ t ≈ t' : L
| lz_ne_pi Ξ L t t' s s' F i j A B :
    t ↘w s →
    t' ↘w s' →
    whne s →
    whne s' →
    force L F →
    F ↘w Pi i j A B →
    ((i , LT A) :: Ξ) ⊩ app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ s) (var 0)
      ≈ app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ s') (var 0) : LT B →
    Ξ ⊩ t ≈ t' : L
| lz_ne_sigma Ξ L t t' s s' F i j A B :
    t ↘w s →
    t' ↘w s' →
    whne s →
    whne s' →
    force L F →
    F ↘w Sigma i j A B →
    Ξ ⊩ pi1 i j A B s ≈ pi1 i j A B s' : LT A →
    Ξ ⊩ pi2 i j A B s ≈ pi2 i j A B s' : LT (B <[ (pi1 i j A B s) .. ]) →
    Ξ ⊩ t ≈ t' : L
| lz_ne_unit Ξ L t t' s s' F k :
    unit_on = true →
    t ↘w s →
    t' ↘w s' →
    whne s →
    whne s' →
    force L F →
    F ↘w Unit k →
    Ξ ⊩ t ≈ t' : L
| lz_whne Ξ L t t' s s' F C U :
    t ↘w s →
    t' ↘w s' →
    whne s →
    whne s' →
    force L F →
    F ↘w C →
    pos_or_whne C →
    Ξ ⊩ s ≈ne s' : U →
    Ξ ⊩ t ≈ t' : L

with lz_ne : lctx → term → term → ltype → Prop :=
| lz_var Ξ x l L :
    lvar Ξ x l L →
    Ξ ⊩ var x ≈ne var x : L
| lz_app Ξ i j A B i' j' A' B' m m' q q' U :
    Ξ ⊩ m ≈ne m' : U →
    Ξ ⊩ q ≈ q' : LPi1 U →
    Ξ ⊩ app i j A B m q ≈ne app i' j' A' B' m' q' : LPi2 U q
| lz_pi1 Ξ i j A B i' j' A' B' m m' U :
    Ξ ⊩ m ≈ne m' : U →
    Ξ ⊩ pi1 i j A B m ≈ne pi1 i' j' A' B' m' : LSig1 U
| lz_pi2 Ξ i j A B i' j' A' B' m m' U :
    Ξ ⊩ m ≈ne m' : U →
    Ξ ⊩ pi2 i j A B m ≈ne pi2 i' j' A' B' m' : LSig2 U (pi1 i j A B m)
| lz_rec Ξ l P P' m m' a a' b b' U :
    Ξ ⊩ m ≈ne m' : U →
    ((lzero , LT Nat) :: Ξ) ⊩ P ≈ P' : LT (Sort l) →
    Ξ ⊩ a ≈ a' : LT (P <[ zero .. ]) →
    ((l , LT P) :: (lzero , LT Nat) :: Ξ) ⊩ b ≈ b' : LT (P <[ psucc ]) →
    Ξ ⊩ rec l P m a b ≈ne rec l P' m' a' b' : LT (P <[ m .. ])

where "Ξ ⊩ t ≈ u : L" := (lz Ξ t u L)
and "Ξ ⊩ t ≈ne u : L" := (lz_ne Ξ t u L).

Scheme lz_mut := Induction for lz Sort Prop
with lz_ne_mut := Induction for lz_ne Sort Prop.

Combined Scheme lz_mutind from lz_mut, lz_ne_mut.

(** ** Contexts of lazy types and contexts

  [lrel Ξ Γ]: the forced types of the entries of [Ξ] are convertible to the types of
  [Γ]. *)

Inductive lrel : lctx → ctx → Prop :=
| lrel_nil : lrel [] ∙
| lrel_cons Ξ Γ L l A A0 :
    lrel Ξ Γ →
    force L A0 →
    Γ ⊢< lsucc l > A0 ≡ A : Sort l →
    lrel ((l , L) :: Ξ) (Γ ,, (l , A)).

(** The context of lazy types of a context *)
Definition lctx_of (Γ : ctx) : lctx := map (λ d, (fst d , LT (snd d))) Γ.

Section TermFirst.

Context `{HI : Injectivity}.

Lemma lrel_of Γ :
  ⊢ Γ →
  lrel (lctx_of Γ) Γ.
Proof.
  intros hΓ. induction hΓ. all: cbn. 1: constructor.
  econstructor. 1: assumption. 1: constructor. apply conv_refl. assumption.
Qed.

Lemma lrel_var_sound Ξ Γ x l L :
  lrel Ξ Γ →
  lvar Ξ x l L →
  ∃ A A0, Γ ∋< l > x : A ∧ force L A0 ∧ Γ ⊢< lsucc l > A0 ≡ A : Sort l.
Proof.
  intros hr hx. induction hx in Γ, hr |- *.
  all: inversion hr as [ | ? Γ0 ? l0 A1 A2 hr' hL hA ]. all: subst.
  - exists (S ⋅ A1), (S ⋅ A2). split. 2: split.
    + constructor.
    + apply force_ren. assumption.
    + eapply conv_weak in hA. 2: (eapply validity_conv_right ; exact hA). exact hA.
  - destruct (IHhx _ hr') as (A & A0 & hx' & hL' & hA0).
    exists (S ⋅ A), (S ⋅ A0). split. 2: split.
    + constructor. assumption.
    + apply force_ren. assumption.
    + eapply conv_weak in hA0. 2: (eapply validity_conv_right ; exact hA). exact hA0.
Qed.

Lemma lrel_var_complete Ξ Γ x l A :
  lrel Ξ Γ →
  Γ ∋< l > x : A →
  ∃ L A0, lvar Ξ x l L ∧ force L A0 ∧ Γ ⊢< lsucc l > A0 ≡ A : Sort l.
Proof.
  intros hr hx. induction hx in Ξ, hr |- *.
  all: inversion hr as [ | Ξ0 ? L0 ? ? A2 hr' hL hA ]. all: subst.
  - exists (lren S L0), (S ⋅ A2). split. 2: split.
    + constructor.
    + apply force_ren. assumption.
    + eapply conv_weak in hA. 2: (eapply validity_conv_right ; exact hA). exact hA.
  - destruct (IHhx _ hr') as (L & A0 & hx' & hL' & hA0).
    exists (lren S L), (S ⋅ A0). split. 2: split.
    + constructor. assumption.
    + apply force_ren. assumption.
    + eapply conv_weak in hA0. 2: (eapply validity_conv_right ; exact hA). exact hA0.
Qed.

(** ** Auxiliary lemmas *)

(** Non-confusion: the whnfs at dependent function types, at dependent pair types and at
  unit types. *)

Ltac noconf h :=
  exfalso ; apply type_inv in h ; inversion h ; subst ;
  match goal with
  | e : _ ⊢< _ > ?T ≡ _ : _, e' : _ ⊢< _ > ?T ≡ _ : _ |- _ =>
    let e2 := fresh in
    pose proof (conv_trans _ _ _ _ _ _ (conv_sym _ _ _ _ _ e) e') as e2 ;
    inj e2
  end.

Lemma whnf_pi_cases Γ l w T i j A B :
  Γ ⊢< l > w : T →
  Γ ⊢< lsucc l > T ≡ Pi i j A B : Sort l →
  whnf w →
  (∃ i' j' A' B' m, w = lam i' j' A' B' m) ∨ whne w.
Proof.
  intros hw hT h. destruct h as [C hC | | | | | | ].
  1: destruct hC.
  all: try solve [ noconf hw ].
  all: eauto 7.
Qed.

Lemma whnf_sigma_cases Γ l w T i j A B :
  Γ ⊢< l > w : T →
  Γ ⊢< lsucc l > T ≡ Sigma i j A B : Sort l →
  whnf w →
  (∃ i' j' A' B' m1 m2, w = pair i' j' A' B' m1 m2) ∨ whne w.
Proof.
  intros hw hT h. destruct h as [C hC | | | | | | ].
  1: destruct hC.
  all: try solve [ noconf hw ].
  all: eauto 8.
Qed.

Lemma whnf_unit_cases Γ l w T k :
  Γ ⊢< l > w : T →
  Γ ⊢< lsucc l > T ≡ Unit k : Sort l →
  whnf w →
  (∃ k', w = star k') ∨ whne w.
Proof.
  intros hw hT h. destruct h as [C hC | | | | | | ].
  1: destruct hC.
  all: try solve [ noconf hw ].
  all: eauto.
Qed.

(** η-expansions and whnfs *)

Lemma ebody_whnf_lam Γ i j A B t i' j' A' B' m :
  Γ ⊢< lmax i j > t : Pi i j A B →
  t ↘w lam i' j' A' B' m →
  Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ m : B.
Proof.
  intros ht hw.
  pose proof (ebody_conv _ _ _ _ _ _ _ (red_w_nf_conv _ _ _ _ _ ht hw)) as h.
  eapply conv_trans. 1: exact h.
  eapply red_w_conv. 2: apply ebody_lam.
  eapply validity_conv_right. exact h.
Qed.

Lemma pi1_whnf_pair Γ i j A B t i' j' A' B' m1 m2 :
  Γ ⊢< lmax i j > t : Sigma i j A B →
  t ↘w pair i' j' A' B' m1 m2 →
  Γ ⊢< i > pi1 i j A B t ≡ m1 : A ∧
  Γ ⊢< j > pi2 i j A B t ≡ m2 : B <[ (pi1 i j A B t) .. ].
Proof.
  intros ht hw.
  pose proof (validity_ty_ty _ _ _ _ ht) as hSig.
  destruct (sigma_ty_inv _ _ _ _ _ _ hSig) as (_ & hA & hB).
  pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as htw.
  assert (h1 : Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A B (pair i' j' A' B' m1 m2) : A).
  { econstructor. 1: exact hA. 1,2: apply conv_refl ; assumption. exact htw. }
  assert (h2 : Γ ⊢< j > pi2 i j A B t ≡ pi2 i j A B (pair i' j' A' B' m1 m2) : B <[ (pi1 i j A B t) .. ]).
  { econstructor. 1: exact hA. 1,2: apply conv_refl ; assumption. exact htw. }
  split.
  - eapply conv_trans. 1: exact h1.
    eapply red_w_conv. 2: constructor. eapply validity_conv_right. exact h1.
  - eapply conv_trans. 1: exact h2.
    eapply red_w_conv. 2: constructor. eapply validity_conv_right. exact h2.
Qed.

Lemma eta_pi_ext Γ i j A B t t' :
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ⊢< lmax i j > t' : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ ebody i j A B t' : B →
  Γ ⊢< lmax i j > t ≡ t' : Pi i j A B.
Proof.
  intros ht ht' h.
  pose proof (validity_ty_ty _ _ _ _ ht) as hPi.
  destruct (pi_ty_inv _ _ _ _ _ _ hPi) as (_ & hA & hB).
  eapply conv_trans. 1: (eapply conv_eta_pi ; eassumption).
  eapply conv_trans. 2: (apply conv_sym ; eapply conv_eta_pi ; eassumption).
  apply conv_lam. 1: assumption.
  - apply conv_refl. assumption.
  - apply conv_refl. assumption.
  - exact h.
Qed.

Lemma eta_sigma_ext Γ i j A B t t' :
  Γ ⊢< lmax i j > t : Sigma i j A B →
  Γ ⊢< lmax i j > t' : Sigma i j A B →
  Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A B t' : A →
  Γ ⊢< j > pi2 i j A B t ≡ pi2 i j A B t' : B <[ (pi1 i j A B t) .. ] →
  Γ ⊢< lmax i j > t ≡ t' : Sigma i j A B.
Proof.
  intros ht ht' h1 h2.
  pose proof (validity_ty_ty _ _ _ _ ht) as hSig.
  destruct (sigma_ty_inv _ _ _ _ _ _ hSig) as (_ & hA & hB).
  eapply conv_trans. 1: (eapply conv_eta_sigma ; eassumption).
  eapply conv_trans. 2: (apply conv_sym ; eapply conv_eta_sigma ; eassumption).
  apply conv_pair. 1: assumption.
  - apply conv_refl. assumption.
  - apply conv_refl. assumption.
  - exact h1.
  - exact h2.
Qed.

Lemma eta_unit_ext Γ l t t' T k :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  Γ ⊢< lsucc l > T ≡ Unit k : Sort l →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hT.
  assert (hU : Γ ⊢< lsucc l > Unit k : Sort l) by (eapply validity_conv_right ; eassumption).
  pose proof (unit_on_unit _ _ _ _ hU) as hon.
  apply type_inv in hU. inversion hU. subst. apply lsucc_inj in lvl_eq. subst.
  eapply conv_conv. 2: (apply conv_sym ; eassumption).
  eapply conv_trans.
  - apply conv_eta_unit. 1: assumption. eapply type_conv. all: eassumption.
  - apply conv_sym. apply conv_eta_unit. 1: assumption. eapply type_conv. all: eassumption.
Qed.

(** Typing of introductions: their types reduce to the corresponding canonical types. *)

Lemma lam_type Γ l T i j A B m :
  Γ ⊢< l > lam i j A B m : T →
  l = lmax i j ∧ ∃ A0 B0, T ↘w Pi i j A0 B0.
Proof.
  intros h. apply type_inv in h. inversion h. subst. split. 1: reflexivity.
  destruct (whnf_pi _ _ _ _ _ _ _ conv_ty) as (A0 & B0 & hw & _). eauto.
Qed.

Lemma pair_type Γ l T i j A B m1 m2 :
  Γ ⊢< l > pair i j A B m1 m2 : T →
  l = lmax i j ∧ ∃ A0 B0, T ↘w Sigma i j A0 B0.
Proof.
  intros h. apply type_inv in h. inversion h. subst. split. 1: reflexivity.
  destruct (whnf_sigma _ _ _ _ _ _ _ conv_ty) as (A0 & B0 & hw & _). eauto.
Qed.

Lemma star_type Γ l T k :
  Γ ⊢< l > star k : T →
  Γ ⊢< lsucc l > T ≡ Unit k : Sort l.
Proof.
  intros h. apply type_inv in h. inversion h. subst. assumption.
Qed.

(** The typing of the reduct of a well-typed term *)
Lemma red_w_typing Γ l t s T :
  Γ ⊢< l > t : T →
  t ↘w s →
  Γ ⊢< l > s : T.
Proof.
  intros ht hw. eapply validity_conv_right. eapply red_w_nf_conv. all: eassumption.
Qed.

(** Eliminations with convertible annotations *)

Lemma pi1_conv Γ i j A B A' B' t u :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lmax i j > t ≡ u : Sigma i j A B →
  Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A' B' u : A.
Proof.
  intros. econstructor. 2-4: eassumption. eapply validity_conv_left. eassumption.
Qed.

Lemma pi2_conv Γ i j A B A' B' t u :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lmax i j > t ≡ u : Sigma i j A B →
  Γ ⊢< j > pi2 i j A B t ≡ pi2 i j A' B' u : B <[ (pi1 i j A B t) .. ].
Proof.
  intros. econstructor. 2-4: eassumption. eapply validity_conv_left. eassumption.
Qed.

Lemma ebody_conv_annot Γ i j A B A' B' t u :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lmax i j > t ≡ u : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ ebody i j A' B' u : B.
Proof.
  intros hAA hBB h.
  assert (hPP : Γ ⊢< lsucc (lmax i j) > Pi i j A B ≡ Pi i j A' B' : Sort (lmax i j))
    by (apply conv_pi' ; assumption).
  assert (hA : Γ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
  pose proof (conv_weak _ _ _ _ _ i A hPP hA) as hPPw. cbn in hPPw.
  destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPPw) as (_ & _ & hAAw & hBBw).
  pose proof (conv_weak _ _ _ _ _ i A h hA) as hw. cbn in hw.
  pose proof (validity_conv_left _ _ _ _ _ hAAw) as hAw.
  unfold ebody. eapply meta_conv_conv.
  1: eapply conv_app.
  - exact hAw.
  - exact hAAw.
  - exact hBBw.
  - exact hw.
  - apply conv_refl. econstructor. 1: (eapply validity_ty_ctx ; exact hAw). constructor.
  - apply ren_up_subst_var0.
Qed.

(** The type of the second component of a pair, with the first projection annotated by
  convertible annotations *)
Lemma pi1_annot Γ i j A B A' B' t :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  Γ ⊢< lsucc j > B <[ (pi1 i j A' B' t) .. ] ≡ B <[ (pi1 i j A B t) .. ] : Sort j.
Proof.
  intros hAA hBB ht. eapply conv_subst1.
  - apply conv_refl. eapply validity_conv_left. exact hBB.
  - apply conv_sym. apply pi1_conv. 1,2: assumption. apply conv_refl. exact ht.
Qed.

(** ** Soundness (Section 8) *)

Lemma lz_sound_gen :
  (∀ Ξ t t' L, Ξ ⊩ t ≈ t' : L → ∀ Γ l T, lrel Ξ Γ → force L T →
    Γ ⊢< l > t : T → Γ ⊢< l > t' : T → Γ ⊢< l > t ≡ t' : T) ∧
  (∀ Ξ S S' L, Ξ ⊩ S ≈ne S' : L → ∀ Γ l T l' T', lrel Ξ Γ →
    Γ ⊢< l > S : T → Γ ⊢< l' > S' : T' →
    ∃ U, force L U ∧ Γ ⊢< lsucc l > U ≡ T : Sort l ∧ Γ ⊢< l > S ≡ S' : T).
Proof.
  apply lz_mutind.
  - (* abstractions *)
    intros Ξ L t t' i j A B m i' j' A' B' m' hw hw' h ih Γ l T hr hL ht ht'.
    destruct (lam_type _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
    assert (htP : Γ ⊢< lmax i j > t : Pi i j A0 B0) by (eapply type_conv ; eassumption).
    assert (htP' : Γ ⊢< lmax i j > t' : Pi i j A0 B0) by (eapply type_conv ; eassumption).
    destruct (pi_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTP)) as (_ & hA0 & hB0).
    pose proof (ebody_whnf_lam _ _ _ _ _ _ _ _ _ _ _ htP hw) as hm.
    pose proof (ebody_whnf_lam _ _ _ _ _ _ _ _ _ _ _ htP' hw') as hm'.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_pi_ext. 1,2: assumption.
    eapply conv_trans. 1: exact hm.
    eapply conv_trans. 2: (apply conv_sym ; exact hm').
    eapply ih.
    + econstructor. 1: exact hr. 1: (eapply force_pi1 ; eassumption). apply conv_refl. assumption.
    + eapply force_pi2_var. all: eassumption.
    + eapply validity_conv_right. exact hm.
    + eapply validity_conv_right. exact hm'.
  - (* abstraction and whne *)
    intros Ξ L t t' i j A B m s' hw hw' hs' h ih Γ l T hr hL ht ht'.
    destruct (lam_type _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
    assert (htP : Γ ⊢< lmax i j > t : Pi i j A0 B0) by (eapply type_conv ; eassumption).
    assert (htP' : Γ ⊢< lmax i j > t' : Pi i j A0 B0) by (eapply type_conv ; eassumption).
    destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htP hw)) as (_ & _ & hAA & hBB & _).
    pose proof (ebody_whnf_lam _ _ _ _ _ _ _ _ _ _ _ htP hw) as hm.
    pose proof (red_w_nf_conv _ _ _ _ _ htP' hw') as hts'.
    pose proof (ebody_conv _ _ _ _ _ _ _ hts') as hs.
    pose proof (ebody_conv_annot _ _ _ _ _ _ _ _ _ hAA hBB
      (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hts'))) as he.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_pi_ext. 1,2: assumption.
    eapply conv_trans. 1: exact hm.
    eapply conv_trans. 2: (apply conv_sym ; exact hs).
    eapply conv_trans. 2: (apply conv_sym ; exact he).
    eapply ih.
    + econstructor. 1: exact hr. 1: (eapply force_pi1 ; eassumption).
      apply conv_refl. eapply validity_conv_left. exact hAA.
    + eapply force_pi2_var. all: eassumption.
    + eapply validity_conv_right. exact hm.
    + eapply validity_conv_right. exact he.
  - (* whne and abstraction *)
    intros Ξ L t t' s i' j' A' B' m' hw hs hw' h ih Γ l T hr hL ht ht'.
    destruct (lam_type _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht' hw')) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
    assert (htP : Γ ⊢< lmax i' j' > t : Pi i' j' A0 B0) by (eapply type_conv ; eassumption).
    assert (htP' : Γ ⊢< lmax i' j' > t' : Pi i' j' A0 B0) by (eapply type_conv ; eassumption).
    destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htP' hw')) as (_ & _ & hAA & hBB & _).
    pose proof (ebody_whnf_lam _ _ _ _ _ _ _ _ _ _ _ htP' hw') as hm'.
    pose proof (red_w_nf_conv _ _ _ _ _ htP hw) as hts.
    pose proof (ebody_conv _ _ _ _ _ _ _ hts) as hs'.
    pose proof (ebody_conv_annot _ _ _ _ _ _ _ _ _ hAA hBB
      (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hts))) as he.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_pi_ext. 1,2: assumption.
    eapply conv_trans. 1: exact hs'.
    eapply conv_trans. 1: exact he.
    eapply conv_trans. 2: (apply conv_sym ; exact hm').
    eapply ih.
    + econstructor. 1: exact hr. 1: (eapply force_pi1 ; eassumption).
      apply conv_refl. eapply validity_conv_left. exact hAA.
    + eapply force_pi2_var. all: eassumption.
    + eapply validity_conv_right. exact he.
    + eapply validity_conv_right. exact hm'.
  - (* pairs *)
    intros Ξ L t t' i j A B m1 m2 i' j' A' B' m1' m2' hw hw' h1 ih1 h2 ih2 Γ l T hr hL ht ht'.
    destruct (pair_type _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< lmax i j > t : Sigma i j A0 B0) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< lmax i j > t' : Sigma i j A0 B0) by (eapply type_conv ; eassumption).
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA0 & hB0).
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htS hw))
      as (_ & _ & hAA & hBB & _).
    pose proof (pi1_annot _ _ _ _ _ _ _ _ hAA hBB htS) as hX.
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS hw) as (hm1 & hm2).
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS' hw') as (hm1' & hm2').
    assert (e1 : Γ ⊢< i > m1 ≡ m1' : A0).
    { eapply ih1. 1: exact hr. 1: (eapply force_sig1 ; eassumption).
      all: eapply validity_conv_right ; eassumption. }
    assert (e11 : Γ ⊢< i > pi1 i j A0 B0 t ≡ pi1 i j A0 B0 t' : A0).
    { eapply conv_trans. 1: exact hm1. eapply conv_trans. 1: exact e1. apply conv_sym. exact hm1'. }
    assert (hBt : Γ ⊢< lsucc j > B0 <[ (pi1 i j A0 B0 t') .. ] ≡ B0 <[ (pi1 i j A0 B0 t) .. ] : Sort j).
    { eapply conv_subst1. 1: (apply conv_refl ; exact hB0). apply conv_sym. exact e11. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_sigma_ext. 1-3: assumption.
    eapply conv_trans. 1: exact hm2.
    eapply conv_trans. 2: (apply conv_sym ; eapply conv_conv ; [ exact hm2' | exact hBt ]).
    eapply conv_conv. 2: exact hX.
    eapply ih2. 1: exact hr.
    + eapply force_sig2. all: eassumption.
    + eapply type_conv. 1: (eapply validity_conv_right ; exact hm2). apply conv_sym. exact hX.
    + eapply type_conv. 2: (apply conv_sym ; exact hX).
      eapply validity_conv_right. eapply conv_conv. 1: exact hm2'. exact hBt.
  - (* pair and whne *)
    intros Ξ L t t' i j A B m1 m2 s' hw hw' hs' h1 ih1 h2 ih2 Γ l T hr hL ht ht'.
    destruct (pair_type _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< lmax i j > t : Sigma i j A0 B0) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< lmax i j > t' : Sigma i j A0 B0) by (eapply type_conv ; eassumption).
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA0 & hB0).
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htS hw))
      as (_ & _ & hAA & hBB & _).
    pose proof (pi1_annot _ _ _ _ _ _ _ _ hAA hBB htS) as hX.
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS hw) as (hm1 & hm2).
    pose proof (red_w_nf_conv _ _ _ _ _ htS' hw') as hts'.
    pose proof (pi1_conv _ _ _ _ _ _ _ _ _ hAA hBB hts') as hp1.
    pose proof (pi2_conv _ _ _ _ _ _ _ _ _ hAA hBB hts') as hp2.
    assert (e1 : Γ ⊢< i > m1 ≡ pi1 i j A B s' : A0).
    { eapply ih1. 1: exact hr. 1: (eapply force_sig1 ; eassumption).
      all: eapply validity_conv_right ; eassumption. }
    assert (e11 : Γ ⊢< i > pi1 i j A0 B0 t ≡ pi1 i j A0 B0 t' : A0).
    { eapply conv_trans. 1: exact hm1. eapply conv_trans. 1: exact e1. apply conv_sym. exact hp1. }
    assert (hBt : Γ ⊢< lsucc j > B0 <[ (pi1 i j A0 B0 t') .. ] ≡ B0 <[ (pi1 i j A0 B0 t) .. ] : Sort j).
    { eapply conv_subst1. 1: (apply conv_refl ; exact hB0). apply conv_sym. exact e11. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_sigma_ext. 1-3: assumption.
    eapply conv_trans. 1: exact hm2.
    eapply conv_trans. 2: (apply conv_sym ; eapply conv_conv ; [ exact hp2 | exact hBt ]).
    eapply conv_conv. 2: exact hX.
    eapply ih2. 1: exact hr.
    + eapply force_sig2. all: eassumption.
    + eapply type_conv. 1: (eapply validity_conv_right ; exact hm2). apply conv_sym. exact hX.
    + eapply type_conv. 2: (apply conv_sym ; exact hX).
      eapply validity_conv_right. eapply conv_conv. 1: exact hp2. exact hBt.
  - (* whne and pair *)
    intros Ξ L t t' s i' j' A' B' m1' m2' hw hs hw' h1 ih1 h2 ih2 Γ l T hr hL ht ht'.
    destruct (pair_type _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht' hw')) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< lmax i' j' > t : Sigma i' j' A0 B0) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< lmax i' j' > t' : Sigma i' j' A0 B0) by (eapply type_conv ; eassumption).
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA0 & hB0).
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htS' hw'))
      as (_ & _ & hAA & hBB & _).
    pose proof (pi1_annot _ _ _ _ _ _ _ _ hAA hBB htS) as hX.
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS' hw') as (hm1' & hm2').
    pose proof (red_w_nf_conv _ _ _ _ _ htS hw) as hts.
    pose proof (pi1_conv _ _ _ _ _ _ _ _ _ hAA hBB hts) as hp1.
    pose proof (pi2_conv _ _ _ _ _ _ _ _ _ hAA hBB hts) as hp2.
    assert (e1 : Γ ⊢< i' > pi1 i' j' A' B' s ≡ m1' : A0).
    { eapply ih1. 1: exact hr. 1: (eapply force_sig1 ; eassumption).
      all: eapply validity_conv_right ; eassumption. }
    assert (e11 : Γ ⊢< i' > pi1 i' j' A0 B0 t ≡ pi1 i' j' A0 B0 t' : A0).
    { eapply conv_trans. 1: exact hp1. eapply conv_trans. 1: exact e1. apply conv_sym. exact hm1'. }
    assert (hBt : Γ ⊢< lsucc j' > B0 <[ (pi1 i' j' A0 B0 t') .. ] ≡ B0 <[ (pi1 i' j' A0 B0 t) .. ] : Sort j').
    { eapply conv_subst1. 1: (apply conv_refl ; exact hB0). apply conv_sym. exact e11. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_sigma_ext. 1-3: assumption.
    eapply conv_trans. 1: exact hp2.
    eapply conv_trans. 2: (apply conv_sym ; eapply conv_conv ; [ exact hm2' | exact hBt ]).
    eapply conv_conv. 2: exact hX.
    eapply ih2. 1: exact hr.
    + eapply force_sig2. all: eassumption.
    + eapply type_conv. 1: (eapply validity_conv_right ; exact hp2). apply conv_sym. exact hX.
    + eapply type_conv. 2: (apply conv_sym ; exact hX).
      eapply validity_conv_right. eapply conv_conv. 1: exact hm2'. exact hBt.
  - (* units *)
    intros Ξ L t t' k k' hon hw hw' Γ l T hr hL ht ht'.
    eapply eta_unit_ext. 1,2: eassumption.
    apply star_type. eapply red_w_typing. 1: exact ht. exact hw.
  - (* unit and whne *)
    intros Ξ L t t' k s' hon hw hw' hs' Γ l T hr hL ht ht'.
    eapply eta_unit_ext. 1,2: eassumption.
    apply star_type. eapply red_w_typing. 1: exact ht. exact hw.
  - (* whne and unit *)
    intros Ξ L t t' s k' hon hw hs hw' Γ l T hr hL ht ht'.
    eapply eta_unit_ext. 1,2: eassumption.
    apply star_type. eapply red_w_typing. 1: exact ht'. exact hw'.
  - (* zero *)
    intros Ξ L t t' hw hw' Γ l T hr hL ht ht'.
    eapply conv_trans. 1: (eapply red_w_nf_conv ; eassumption).
    apply conv_sym. eapply red_w_nf_conv. all: eassumption.
  - (* successor *)
    intros Ξ L t t' m m' hw hw' h ih Γ l T hr hL ht ht'.
    pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as htm.
    pose proof (red_w_nf_conv _ _ _ _ _ ht' hw') as htm'.
    pose proof (validity_conv_right _ _ _ _ _ htm) as hs. apply type_inv in hs. inversion hs. subst.
    pose proof (validity_conv_right _ _ _ _ _ htm') as hs'. apply type_inv in hs'. inversion hs'. subst.
    eapply conv_trans. 1: exact htm.
    eapply conv_trans. 2: (apply conv_sym ; exact htm').
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    constructor. eapply ih. 1: exact hr. 1: constructor. all: assumption.
  - (* universe *)
    intros Ξ L t t' k hw hw' Γ l T hr hL ht ht'.
    eapply conv_trans. 1: (eapply red_w_nf_conv ; eassumption).
    apply conv_sym. eapply red_w_nf_conv. all: eassumption.
  - (* unit type *)
    intros Ξ L t t' k hon hw hw' Γ l T hr hL ht ht'.
    eapply conv_trans. 1: (eapply red_w_nf_conv ; eassumption).
    apply conv_sym. eapply red_w_nf_conv. all: eassumption.
  - (* natural numbers *)
    intros Ξ L t t' hw hw' Γ l T hr hL ht ht'.
    eapply conv_trans. 1: (eapply red_w_nf_conv ; eassumption).
    apply conv_sym. eapply red_w_nf_conv. all: eassumption.
  - (* Π types *)
    intros Ξ L t t' i j A B A' B' hw hw' hA ihA hB ihB Γ l T hr hL ht ht'.
    pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as htP.
    pose proof (red_w_nf_conv _ _ _ _ _ ht' hw') as htP'.
    pose proof (validity_conv_right _ _ _ _ _ htP) as hP. apply type_inv in hP.
    inversion hP. subst. clear hP.
    pose proof (validity_conv_right _ _ _ _ _ htP') as hP'. apply type_inv in hP'.
    inversion hP'. subst. clear hP'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ A' : Sort i).
    { eapply ihA. 1: exact hr. 1: constructor. all: assumption. }
    eapply conv_trans. 1: exact htP.
    eapply conv_trans. 2: (apply conv_sym ; exact htP').
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply conv_pi'. 1: assumption.
    eapply ihB.
    + econstructor. 1: exact hr. 1: constructor. apply conv_refl. assumption.
    + constructor.
    + assumption.
    + eapply ty_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - (* Σ types *)
    intros Ξ L t t' i j A B A' B' hw hw' hA ihA hB ihB Γ l T hr hL ht ht'.
    pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as htP.
    pose proof (red_w_nf_conv _ _ _ _ _ ht' hw') as htP'.
    pose proof (validity_conv_right _ _ _ _ _ htP) as hP. apply type_inv in hP.
    inversion hP. subst. clear hP.
    pose proof (validity_conv_right _ _ _ _ _ htP') as hP'. apply type_inv in hP'.
    inversion hP'. subst. clear hP'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ A' : Sort i).
    { eapply ihA. 1: exact hr. 1: constructor. all: assumption. }
    eapply conv_trans. 1: exact htP.
    eapply conv_trans. 2: (apply conv_sym ; exact htP').
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply conv_sigma'. 1: assumption.
    eapply ihB.
    + econstructor. 1: exact hr. 1: constructor. apply conv_refl. assumption.
    + constructor.
    + assumption.
    + eapply ty_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - (* whnes at Π types *)
    intros Ξ L t t' s s' F i j A B hw hw' hs hs' hF hFw h ih Γ l T hr hL ht ht'.
    pose proof (force_det _ _ _ hF hL). subst.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hFw) as hTP.
    destruct (pi_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTP)) as (-> & hA & hB).
    assert (htP : Γ ⊢< lmax i j > t : Pi i j A B) by (eapply type_conv ; eassumption).
    assert (htP' : Γ ⊢< lmax i j > t' : Pi i j A B) by (eapply type_conv ; eassumption).
    pose proof (red_w_nf_conv _ _ _ _ _ htP hw) as hts.
    pose proof (red_w_nf_conv _ _ _ _ _ htP' hw') as hts'.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_trans. 1: exact hts.
    eapply conv_trans. 2: (apply conv_sym ; exact hts').
    apply eta_pi_ext. 1,2: (eapply validity_conv_right ; eassumption).
    eapply ih.
    + econstructor. 1: exact hr. 1: constructor. apply conv_refl. assumption.
    + constructor.
    + apply ebody_typing. eapply validity_conv_right. exact hts.
    + apply ebody_typing. eapply validity_conv_right. exact hts'.
  - (* whnes at Σ types *)
    intros Ξ L t t' s s' F i j A B hw hw' hs hs' hF hFw h1 ih1 h2 ih2 Γ l T hr hL ht ht'.
    pose proof (force_det _ _ _ hF hL). subst.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hFw) as hTS.
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (-> & hA & hB).
    assert (htS : Γ ⊢< lmax i j > t : Sigma i j A B) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< lmax i j > t' : Sigma i j A B) by (eapply type_conv ; eassumption).
    pose proof (red_w_nf_conv _ _ _ _ _ htS hw) as hts.
    pose proof (red_w_nf_conv _ _ _ _ _ htS' hw') as hts'.
    pose proof (validity_conv_right _ _ _ _ _ hts) as hsS.
    pose proof (validity_conv_right _ _ _ _ _ hts') as hsS'.
    assert (e1 : Γ ⊢< i > pi1 i j A B s ≡ pi1 i j A B s' : A).
    { eapply ih1. 1: exact hr. 1: constructor. all: econstructor ; eassumption. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_trans. 1: exact hts.
    eapply conv_trans. 2: (apply conv_sym ; exact hts').
    apply eta_sigma_ext. 1-3: assumption.
    eapply ih2. 1: exact hr. 1: constructor.
    + econstructor. all: eassumption.
    + eapply type_conv. 1: (econstructor ; eassumption).
      eapply conv_subst1. 1: (apply conv_refl ; eassumption). apply conv_sym. assumption.
  - (* whnes at unit types *)
    intros Ξ L t t' s s' F k hon hw hw' hs hs' hF hFw Γ l T hr hL ht ht'.
    pose proof (force_det _ _ _ hF hL). subst.
    eapply eta_unit_ext. 1,2: eassumption.
    eapply red_w_ty_conv. all: eassumption.
  - (* whnes *)
    intros Ξ L t t' s s' F C U hw hw' hs hs' hF hFw hC h ih Γ l T hr hL ht ht'.
    pose proof (force_det _ _ _ hF hL). subst.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hFw) as hTC.
    assert (htC : Γ ⊢< l > t : C) by (eapply type_conv ; eassumption).
    assert (htC' : Γ ⊢< l > t' : C) by (eapply type_conv ; eassumption).
    assert (hts : Γ ⊢< l > t ≡ s : C) by (eapply red_w_nf_conv ; eassumption).
    assert (hts' : Γ ⊢< l > t' ≡ s' : C) by (eapply red_w_nf_conv ; eassumption).
    destruct (ih Γ l C l C hr) as (U0 & _ & _ & hss').
    1,2: eapply validity_conv_right ; eassumption.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_trans. 1: eassumption.
    eapply conv_trans. 1: eassumption.
    apply conv_sym. assumption.
  - (* variable *)
    intros Ξ x l0 L hx Γ l T l' T' hr hS hS'.
    destruct (lrel_var_sound _ _ _ _ _ hr hx) as (A & A0 & hx' & hL & hA).
    pose proof hS as hS0. apply type_inv in hS0. inversion hS0. subst.
    destruct (var_unique _ _ _ _ _ _ hx' var_in_ctx) as [<- <-].
    exists A0. split. 1: assumption. split.
    + eapply conv_trans. 1: exact hA. apply conv_sym. assumption.
    + apply conv_refl. assumption.
  - (* application *)
    intros Ξ i j A B i' j' A' B' m m' q q' U hm ihm hq ihq Γ l T l' T' hr hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ _ hr t_Wt t_Wt0) as (U0 & hU & hUP & hmm').
    destruct (whnf_pi _ _ _ _ _ _ _ hUP) as (A0 & B0 & hUw & hA0 & hB0).
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    assert (hqq : Γ ⊢< i > q ≡ q' : A0).
    { eapply ihq. 1: exact hr. 1: (eapply force_pi1 ; eassumption).
      - eapply type_conv. 1: eassumption. apply conv_sym. assumption.
      - eapply type_conv. 1: eassumption. apply conv_sym. eapply conv_trans. 1: eassumption.
        exact hAA'. }
    exists (B0 <[ q .. ]). split. 2: split.
    + eapply force_pi2. all: eassumption.
    + eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1.
      * eapply conv_conv_ext. 1: exact hB0. exact hA0.
      * apply conv_refl. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. 1-4: eassumption.
      eapply conv_conv. 1: exact hqq. assumption.
  - (* first projection *)
    intros Ξ i j A B i' j' A' B' m m' U hm ihm Γ l T l' T' hr hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ _ hr t_Wt t_Wt0) as (U0 & hU & hUP & hmm').
    destruct (whnf_sigma _ _ _ _ _ _ _ hUP) as (A0 & B0 & hUw & hA0 & hB0).
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    exists A0. split. 2: split.
    + eapply force_sig1. all: eassumption.
    + eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. all: eassumption.
  - (* second projection *)
    intros Ξ i j A B i' j' A' B' m m' U hm ihm Γ l T l' T' hr hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ _ hr t_Wt t_Wt0) as (U0 & hU & hUP & hmm').
    destruct (whnf_sigma _ _ _ _ _ _ _ hUP) as (A0 & B0 & hUw & hA0 & hB0).
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    exists (B0 <[ (pi1 i j A B m) .. ]). split. 2: split.
    + eapply force_sig2. all: eassumption.
    + eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1.
      * eapply conv_conv_ext. 1: exact hB0. exact hA0.
      * apply conv_refl. econstructor. all: eassumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. all: eassumption.
  - (* recursor *)
    intros Ξ k P P' m m' a a' b b' U hm ihm hP ihP ha iha hb ihb Γ l T l' T' hr hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ _ hr t_Wt t_Wt0) as (U0 & _ & _ & hmm').
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eassumption).
    assert (hrN : lrel ((lzero , LT Nat) :: Ξ) (Γ ,, (lzero , Nat))).
    { econstructor. 1: exact hr. 1: constructor. apply conv_refl. constructor. assumption. }
    pose proof (ihP _ _ _ hrN (force_T _) P_Wt P_Wt0) as hPP.
    exists (P <[ m .. ]). split. 2: split.
    + constructor.
    + apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. 1-3: assumption.
      * eapply iha. 1: exact hr. 1: constructor. 1: assumption.
        eapply type_conv. 1: eassumption.
        eapply conv_subst1. 1: (apply conv_sym ; eassumption). apply conv_refl. constructor. assumption.
      * eapply ihb. 2: constructor. 2: assumption.
        -- econstructor. 1: exact hrN. 1: constructor. apply conv_refl. assumption.
        -- eapply ty_conv_ext. 2: (apply conv_sym ; exact hPP).
           eapply type_conv. 1: exact b_Wt0. apply conv_psucc. apply conv_sym. assumption.
Qed.

(** Soundness of the term-first checker (Section 8) *)
Theorem lz_sound Γ l t t' T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  lctx_of Γ ⊩ t ≈ t' : LT T →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' h. eapply (proj1 lz_sound_gen). 1: exact h. 2: constructor. 2,3: assumption.
  apply lrel_of. eapply validity_ty_ctx. eassumption.
Qed.

(** ** Weak head normalisation without unit types (Theorem 8.9) *)

(** A term is weak head normalising if it has a whnf
  (Definition 8.8). *)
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

(** The claim in the proof of Theorem 8.9: without unit types, a term with a derivation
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

(** Theorem 8.9 *)
Theorem whn_no_unit Γ l t T :
  unit_on = false →
  rfn Γ l t T →
  whn t.
Proof.
  intros hoff (u & hu & h).
  destruct (algo_complete _ _ _ _ _ h hu) as (v & hv & _).
  eapply (proj1 (algo_whn hoff)). eassumption.
Qed.

(** ** Completeness (Theorem 8.10)

  As for the completeness of the algorithm (Theorem 4.7), by induction on the size of a
  long normal form [u] of the terms compared, assuming that every reduction-free
  normalisable term is weak head normalising (Theorem 8.9, Question 8.12). The context
  and the type are those of the term-first checker: [Ξ] represents [Γ] ([lrel], Definition
  8.3), and the forced type of [L] is [T]. *)

Definition rfn_whn := ∀ Γ l t T, rfn Γ l t T → whn t.

(** Statement (P) of the proof, for the term-first checker. *)
Definition lz_compl u := ∀ Ξ Γ l L T t t',
  lrel Ξ Γ →
  force L T →
  Γ ⊢nf< l > u : T →
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢< l > t' ≡ u : T →
  Ξ ⊩ t ≈ t' : L.

Section Completeness.

Context (HW : rfn_whn).

(** Statement (Q) of the proof, for the term-first checker, assuming (P) for smaller
  terms. *)
Lemma lz_complete_ne :
  ∀ Γ l n T, Γ ⊢ne< l > n : T →
  (∀ u, size u < size n → lz_compl u) →
  ∀ Ξ m m', lrel Ξ Γ → Γ ⊢ m ∼ne n → Γ ⊢ m' ∼ne n →
  ∃ LU U, Ξ ⊩ m ≈ne m' : LU ∧ force LU U ∧ Γ ⊢< lsucc l > U ≡ T : Sort l.
Proof.
  induction 1 as [ Γ x l A hΓ hx | Γ i j A0 B0 n1 v1 hA0 hB0 hn1 ihn hv1
    | Γ i j A0 B0 n1 hA0 hB0 hn1 ihn | Γ i j A0 B0 n1 hA0 hB0 hn1 ihn
    | Γ k P0 n1 v1 v2 hP0 hn1 ihn hv1 hv2 | Γ l n T T' hn ihn hTT' ].
  all: intros hsz Ξ m m' hr hmn hmn'.
  - (* variable *)
    inversion hmn. inversion hmn'. subst.
    destruct (lrel_var_complete _ _ _ _ _ hr hx) as (L & A1 & hlv & hL & hA1).
    exists L, A1. split. 2: split. 2,3: assumption.
    eapply lz_var. eassumption.
  - (* application *)
    inversion hmn as [| ? ? Am Bm m1 q ? ? ? ? cAm cBm cm1 cq | | | ]. subst.
    inversion hmn' as [| ? ? Am' Bm' m1' q' ? ? ? ? cAm' cBm' cm1' cq' | | | ]. subst.
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) Ξ m1 m1' hr cm1 cm1') as (LU & U & hn & hLU & hU).
    destruct (whnf_pi _ _ _ _ _ _ _ hU) as (A & B & hUw & hAA & hBB).
    assert (hqv : Γ ⊢< i > q ≡ v1 : A).
    { eapply conv_conv. 1: exact cq. eapply conv_trans. 1: exact cAm. apply conv_sym. exact hAA. }
    assert (hq'v : Γ ⊢< i > q' ≡ v1 : A).
    { eapply conv_conv. 1: exact cq'. eapply conv_trans. 1: exact cAm'. apply conv_sym. exact hAA. }
    exists (LPi2 LU q), (B <[ q .. ]). split. 2: split.
    + eapply lz_app. 1: exact hn.
      eapply (hsz v1 ltac:(cbn ; lia)). 1: exact hr. 1: (eapply force_pi1 ; eassumption).
      1: (eapply nf_conv ; [ exact hv1 | apply conv_sym ; exact hAA ]).
      1: exact hqv. exact hq'v.
    + eapply force_pi2. all: eassumption.
    + eapply conv_subst1. 1: exact hBB. exact hqv.
  - (* first projection *)
    inversion hmn as [| | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | | ]. subst.
    inversion hmn' as [| | ? ? Am' Bm' m1' ? ? ? cAm' cBm' cm1' | | ]. subst.
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) Ξ m1 m1' hr cm1 cm1') as (LU & U & hn & hLU & hU).
    destruct (whnf_sigma _ _ _ _ _ _ _ hU) as (A & B & hUw & hAA & hBB).
    exists (LSig1 LU), A. split. 2: split.
    + eapply lz_pi1. exact hn.
    + eapply force_sig1. all: eassumption.
    + exact hAA.
  - (* second projection *)
    inversion hmn as [| | | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | ]. subst.
    inversion hmn' as [| | | ? ? Am' Bm' m1' ? ? ? cAm' cBm' cm1' | ]. subst.
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) Ξ m1 m1' hr cm1 cm1') as (LU & U & hn & hLU & hU).
    destruct (whnf_sigma _ _ _ _ _ _ _ hU) as (A & B & hUw & hAA & hBB).
    pose proof (whne_cmp_sound _ _ _ _ _ (whne_cmp_typing _ _ _ _ _ (ne_typing _ _ _ _ hn1) cm1) cm1) as hm1.
    exists (LSig2 LU (pi1 i j Am Bm m1)), (B <[ (pi1 i j Am Bm m1) .. ]). split. 2: split.
    + eapply lz_pi2. exact hn.
    + eapply force_sig2. all: eassumption.
    + eapply conv_subst1. 1: exact hBB. eapply conv_conv.
      * apply pi1_conv. 1,2: assumption.
        eapply conv_conv. 1: exact hm1. apply conv_sym. apply conv_sigma'. all: assumption.
      * eapply conv_trans. 1: exact cAm. apply conv_sym. exact hAA.
  - (* recursor *)
    inversion hmn as [| | | | ? Pm m1 a b ? ? ? ? cPm cm1 cav cbv]. subst.
    inversion hmn' as [| | | | ? Pm' m1' a' b' ? ? ? ? cPm' cm1' cav' cbv']. subst.
    pose proof (ne_typing _ _ _ _ hn1) as hn1t.
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; exact hn1t).
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) Ξ m1 m1' hr cm1 cm1') as (LU & U & hn & _).
    pose proof (whne_cmp_sound _ _ _ _ _ (whne_cmp_typing _ _ _ _ _ hn1t cm1) cm1) as hm1.
    assert (hrN : lrel ((lzero , LT Nat) :: Ξ) (Γ ,, (lzero , Nat))).
    { econstructor. 1: exact hr. 1: constructor. apply conv_refl. constructor. assumption. }
    assert (hP'P : Γ ,, (lzero , Nat) ⊢< lsucc k > Pm' ≡ Pm : Sort k).
    { eapply conv_trans. 1: exact cPm'. apply conv_sym. exact cPm. }
    exists (LT (Pm <[ m1 .. ])), (Pm <[ m1 .. ]). split. 2: split.
    + eapply lz_rec. 1: exact hn.
      * eapply (hsz P0 ltac:(cbn ; lia)). 1: exact hrN. 1: constructor. 1: exact hP0.
        1: exact cPm. exact cPm'.
      * eapply (hsz v1 ltac:(cbn ; lia)). 1: exact hr. 1: constructor.
        -- eapply nf_conv. 1: exact hv1.
           eapply conv_subst1. 1: (apply conv_sym ; exact cPm). apply conv_refl. constructor. assumption.
        -- exact cav.
        -- eapply conv_conv. 1: exact cav'.
           eapply conv_subst1. 1: exact hP'P. apply conv_refl. constructor. assumption.
      * eapply (hsz v2 ltac:(cbn ; lia)).
        -- econstructor. 1: exact hrN. 1: constructor.
           apply conv_refl. eapply validity_conv_left. exact cPm.
        -- constructor.
        -- eapply nf_conv_ctx. 2: (apply ctx_conv_rec ; apply conv_sym ; exact cPm).
           eapply nf_conv. 1: exact hv2. apply conv_psucc. apply conv_sym. exact cPm.
        -- exact cbv.
        -- eapply conv_conv_ext. 2: exact hP'P.
           eapply conv_conv. 1: exact cbv'. apply conv_psucc. exact hP'P.
    + constructor.
    + eapply conv_subst1. 1: exact cPm. exact hm1.
  - (* conversion *)
    destruct (ihn hsz Ξ m m' hr hmn hmn') as (LU & U & h1 & h2 & h3).
    exists LU, U. split. 2: split. 1,2: assumption.
    eapply conv_trans. 1: exact h3. exact hTT'.
Qed.

(** Statement (P) of the proof, by induction on the size of [u]. *)
Lemma lz_complete_gen u : lz_compl u.
Proof.
  induction u as [u ih] using (well_founded_ind (well_founded_ltof _ size)).
  unfold ltof in ih.
  intros Ξ Γ l L T t t' hr hL hu ht ht'.
  pose proof hu as hinv. apply nf_inv in hinv.
  inversion hinv as [ k ? hΓ el hT | i j A0 B0 ? hA0 hB0 el hT | i j A0 B0 ? hA0 hB0 el hT
    | k ? hΓ el hT | ? hΓ el hT | k ? hΓ el hT | ? hΓ el hT | v0 ? hv0 el hT
    | i j A0 B0 v0 ? hA0 hB0 hv0 el hT | i j A0 B0 a b ? hA0 hB0 ha hb el hT | ? T0 ? hn hT0 hT ].
  all: subst.
  - (* universe *)
    apply lz_sort with (k := k).
    + eapply whnf_sort. eapply conv_conv. 1: exact ht. exact hT.
    + eapply whnf_sort. eapply conv_conv. 1: exact ht'. exact hT.
  - (* Π *)
    destruct (whnf_pi _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht hT)) as (A & B & htw & hAA & hBB).
    destruct (whnf_pi _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht' hT)) as (A' & B' & htw' & hAA' & hBB').
    eapply lz_pi_ty. 1: exact htw. 1: exact htw'.
    + eapply (ih A0 ltac:(cbn ; lia)). 1: exact hr. 1: constructor. 1: exact hA0. 1: exact hAA. exact hAA'.
    + eapply (ih B0 ltac:(cbn ; lia)).
      * econstructor. 1: exact hr. 1: constructor. apply conv_refl. eapply validity_conv_left. exact hAA.
      * constructor.
      * eapply nf_conv_ctx. 1: exact hB0. apply ctx_conv_ext. apply conv_sym. exact hAA.
      * exact hBB.
      * eapply conv_conv_ext. 1: exact hBB'. eapply conv_trans. 1: exact hAA'. apply conv_sym. exact hAA.
  - (* Σ *)
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht hT)) as (A & B & htw & hAA & hBB).
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht' hT)) as (A' & B' & htw' & hAA' & hBB').
    eapply lz_sigma_ty. 1: exact htw. 1: exact htw'.
    + eapply (ih A0 ltac:(cbn ; lia)). 1: exact hr. 1: constructor. 1: exact hA0. 1: exact hAA. exact hAA'.
    + eapply (ih B0 ltac:(cbn ; lia)).
      * econstructor. 1: exact hr. 1: constructor. apply conv_refl. eapply validity_conv_left. exact hAA.
      * constructor.
      * eapply nf_conv_ctx. 1: exact hB0. apply ctx_conv_ext. apply conv_sym. exact hAA.
      * exact hBB.
      * eapply conv_conv_ext. 1: exact hBB'. eapply conv_trans. 1: exact hAA'. apply conv_sym. exact hAA.
  - (* unit type *)
    apply lz_unit_ty with (k := k).
    + eapply unit_on_unit. eapply nf_typing. exact hu.
    + eapply whnf_unit. eapply conv_conv. 1: exact ht. exact hT.
    + eapply whnf_unit. eapply conv_conv. 1: exact ht'. exact hT.
  - (* natural numbers *)
    apply lz_nat.
    + eapply whnf_nat. eapply conv_conv. 1: exact ht. exact hT.
    + eapply whnf_nat. eapply conv_conv. 1: exact ht'. exact hT.
  - (* unit *)
    pose proof (unit_on_unit _ _ _ _ (validity_conv_right _ _ _ _ _ hT)) as hon.
    pose proof (whnf_unit _ _ _ _ hT) as hTw.
    destruct (HW _ _ _ _ (ex_intro _ _ (conj hu ht))) as (w & hw).
    destruct (HW _ _ _ _ (ex_intro _ _ (conj hu ht'))) as (w' & hw').
    pose proof (red_w_typing _ _ _ _ _ (validity_conv_left _ _ _ _ _ ht) hw) as hwT.
    pose proof (red_w_typing _ _ _ _ _ (validity_conv_left _ _ _ _ _ ht') hw') as hw'T.
    destruct (whnf_unit_cases _ _ _ _ _ hwT hT (proj2 hw)) as [(k1 & ->) | hs].
    all: destruct (whnf_unit_cases _ _ _ _ _ hw'T hT (proj2 hw')) as [(k1' & ->) | hs'].
    + eapply lz_star. 1: exact hon. 1: exact hw. exact hw'.
    + eapply lz_star_ne. 1: exact hon. 1: exact hw. 1: exact hw'. exact hs'.
    + eapply lz_ne_star. 1: exact hon. 1: exact hw. 1: exact hs. exact hw'.
    + eapply lz_ne_unit. 1: exact hon. 1: exact hw. 1: exact hw'. 1: exact hs. 1: exact hs'.
      1: exact hL. exact hTw.
  - (* zero *)
    apply lz_zero.
    + eapply zero_whnf. eapply conv_conv. 1: exact ht. exact hT.
    + eapply zero_whnf. eapply conv_conv. 1: exact ht'. exact hT.
  - (* successor *)
    destruct (succ_whnf Γ t v0) as (s & hts & hs). 1: (eapply conv_conv ; [ exact ht | exact hT ]).
    destruct (succ_whnf Γ t' v0) as (s' & hts' & hs'). 1: (eapply conv_conv ; [ exact ht' | exact hT ]).
    eapply lz_succ. 1: exact hts. 1: exact hts'.
    eapply (ih v0 ltac:(cbn ; lia)). 1: exact hr. 1: constructor. 1: exact hv0. 1: exact hs. exact hs'.
  - (* λ *)
    destruct (whnf_pi Γ (lmax i j) T i j A0 B0 hT) as (A & B & hTw & hAA & hBB).
    assert (hTP : Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j)).
    { eapply red_w_nf_conv. 2: exact hTw. eapply validity_conv_left. exact hT. }
    assert (hv : Γ ,, (i , A) ⊢nf< j > v0 : B).
    { eapply nf_conv. 2: (apply conv_sym ; exact hBB).
      eapply nf_conv_ctx. 1: exact hv0. apply ctx_conv_ext. apply conv_sym. exact hAA. }
    (* the whnfs of the terms convertible to [u] *)
    assert (hcase : ∀ x, Γ ⊢< lmax i j > x ≡ lam i j A0 B0 v0 : T →
      (∃ A1 B1 m, x ↘w lam i j A1 B1 m ∧ Γ ,, (i , A) ⊢< j > m ≡ v0 : B ∧
        Γ ⊢< lsucc i > A ≡ A1 : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j) ∨
      (∃ s, x ↘w s ∧ whne s ∧ Γ ⊢< lmax i j > s : Pi i j A B ∧
        Γ ,, (i , A) ⊢< j > ebody i j A B s ≡ v0 : B)).
    { intros x hx.
      assert (hxP : Γ ⊢< lmax i j > x ≡ lam i j A0 B0 v0 : Pi i j A B) by (eapply conv_conv ; eassumption).
      pose proof (ebody_conv _ _ _ _ _ _ _ hxP) as hb.
      assert (he : Γ ,, (i , A) ⊢< j > ebody i j A B x ≡ v0 : B).
      { eapply conv_trans. 1: exact hb. eapply red_w_conv.
        - eapply validity_conv_right. exact hb.
        - apply ebody_lam. }
      destruct (HW _ _ _ _ (ex_intro _ _ (conj hu hx))) as (w & hw).
      assert (hxw : Γ ⊢< lmax i j > x ≡ w : Pi i j A B).
      { eapply red_w_nf_conv. 2: exact hw. eapply validity_conv_left. exact hxP. }
      destruct (whnf_pi_cases _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hxw)
        (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hTP)) (proj2 hw))
        as [(i1 & j1 & A1 & B1 & m & ->) | hs].
      - left.
        destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hxw))
          as (<- & <- & hA1 & hB1 & _).
        exists A1, B1, m. split. 1: exact hw. split. 2: split. 2,3: assumption.
        eapply conv_trans. 2: exact he. apply conv_sym.
        eapply ebody_whnf_lam. 1: (eapply validity_conv_left ; exact hxP). exact hw.
      - right. exists w. split. 1: exact hw. split. 1: exact hs. split.
        + eapply validity_conv_right. exact hxw.
        + eapply conv_trans. 2: exact he. apply ebody_conv. apply conv_sym. exact hxw. }
    pose proof (force_pi1 _ _ _ _ _ _ hL hTw) as hL1.
    pose proof (force_pi2_var _ _ _ _ _ _ hL hTw) as hL2.
    assert (hrx : lrel ((i , LPi1 L) :: Ξ) (Γ ,, (i , A))).
    { econstructor. 1: exact hr. 1: exact hL1. apply conv_refl. eapply validity_conv_left. exact hAA. }
    destruct (hcase t ht) as [(A1 & B1 & m & hw & hm & hA1 & hB1) | (s & hw & hs & hsP & hm)].
    all: destruct (hcase t' ht') as [(A1' & B1' & m' & hw' & hm' & hA1' & hB1') | (s' & hw' & hs' & hs'P & hm')].
    + eapply lz_lam. 1: exact hw. 1: exact hw'.
      eapply (ih v0 ltac:(cbn ; lia)). 1: exact hrx. 1: exact hL2. 1: exact hv. 1: exact hm. exact hm'.
    + eapply lz_lam_ne. 1: exact hw. 1: exact hw'. 1: exact hs'.
      eapply (ih v0 ltac:(cbn ; lia)). 1: exact hrx. 1: exact hL2. 1: exact hv. 1: exact hm.
      eapply conv_trans. 2: exact hm'. apply conv_sym.
      apply ebody_conv_annot. 1,2: assumption. apply conv_refl. exact hs'P.
    + eapply lz_ne_lam. 1: exact hw. 1: exact hs. 1: exact hw'.
      eapply (ih v0 ltac:(cbn ; lia)). 1: exact hrx. 1: exact hL2. 1: exact hv. 2: exact hm'.
      eapply conv_trans. 2: exact hm. apply conv_sym.
      apply ebody_conv_annot. 1,2: assumption. apply conv_refl. exact hsP.
    + eapply lz_ne_pi. 1: exact hw. 1: exact hw'. 1: exact hs. 1: exact hs'. 1: exact hL. 1: exact hTw.
      eapply (ih v0 ltac:(cbn ; lia)). 2: constructor. 2: exact hv. 2: exact hm. 2: exact hm'.
      econstructor. 1: exact hr. 1: constructor. apply conv_refl. eapply validity_conv_left. exact hAA.
  - (* pair *)
    destruct (whnf_sigma Γ (lmax i j) T i j A0 B0 hT) as (A & B & hTw & hAA & hBB).
    assert (hTS : Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j)).
    { eapply red_w_nf_conv. 2: exact hTw. eapply validity_conv_left. exact hT. }
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA & hB).
    pose (p := pair i j A0 B0 a b).
    assert (hp1 : ∀ x, Γ ⊢< lmax i j > x ≡ p : Sigma i j A B → Γ ⊢< i > pi1 i j A B x ≡ a : A).
    { intros x hx. eapply conv_trans.
      1: (econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact hx ]).
      eapply red_w_conv. 2: constructor.
      eapply validity_conv_right.
      econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact hx ]. }
    assert (hp2 : ∀ x, Γ ⊢< lmax i j > x ≡ p : Sigma i j A B →
      Γ ⊢< j > pi2 i j A B x ≡ b : B <[ (pi1 i j A B x) .. ]).
    { intros x hx. eapply conv_trans.
      1: (econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact hx ]).
      eapply red_w_conv. 2: constructor.
      eapply validity_conv_right.
      econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact hx ]. }
    assert (hB2 : ∀ x y, Γ ⊢< lmax i j > x ≡ y : Sigma i j A B →
      Γ ⊢< lsucc j > B <[ (pi1 i j A B x) .. ] ≡ B <[ (pi1 i j A B y) .. ] : Sort j).
    { intros x y hxy. eapply conv_subst1. 1: (apply conv_refl ; exact hB).
      apply pi1_conv. 1,2: apply conv_refl ; assumption. assumption. }
    (* the second projections, at the type given by any term convertible to [u] *)
    assert (hp2' : ∀ x y, Γ ⊢< lmax i j > x ≡ p : Sigma i j A B →
      Γ ⊢< lmax i j > y ≡ p : Sigma i j A B →
      Γ ⊢< j > pi2 i j A B x ≡ b : B <[ (pi1 i j A B y) .. ]).
    { intros x y hx hy. eapply conv_conv. 1: exact (hp2 x hx).
      apply hB2. eapply conv_trans. 1: exact hx. apply conv_sym. exact hy. }
    assert (hv1 : Γ ⊢nf< i > a : A) by (eapply nf_conv ; [ exact ha | apply conv_sym ; exact hAA ]).
    assert (hv2 : ∀ y, Γ ⊢< lmax i j > y ≡ p : Sigma i j A B → Γ ⊢nf< j > b : B <[ (pi1 i j A B y) .. ]).
    { intros y hy. eapply nf_conv. 1: exact hb. apply conv_sym.
      eapply conv_subst1. 1: exact hBB. apply hp1. exact hy. }
    (* the types of second components, with other annotations *)
    assert (hB3 : ∀ x A1 B1, Γ ⊢< lsucc i > A ≡ A1 : Sort i → Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
      Γ ⊢< lmax i j > x ≡ p : Sigma i j A B →
      Γ ⊢< lsucc j > B <[ (pi1 i j A B x) .. ] ≡ B <[ (pi1 i j A1 B1 x) .. ] : Sort j).
    { intros x A1 B1 hA1 hB1 hx. apply conv_sym. apply pi1_annot. 1,2: assumption.
      eapply validity_conv_left. exact hx. }
    (* projections of a whne along other annotations *)
    assert (hann : ∀ s A1 B1, Γ ⊢< lsucc i > A ≡ A1 : Sort i → Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
      Γ ⊢< lmax i j > s ≡ p : Sigma i j A B →
      Γ ⊢< i > pi1 i j A1 B1 s ≡ a : A ∧
      ∀ y, Γ ⊢< lmax i j > y ≡ p : Sigma i j A B → Γ ⊢< j > pi2 i j A1 B1 s ≡ b : B <[ (pi1 i j A B y) .. ]).
    { intros s A1 B1 hA1 hB1 hs. split.
      - eapply conv_trans. 2: exact (hp1 s hs). apply conv_sym.
        apply pi1_conv. 1,2: assumption. apply conv_refl. eapply validity_conv_left. exact hs.
      - intros y hy. eapply conv_trans. 2: exact (hp2' s y hs hy). apply conv_sym.
        eapply conv_conv.
        + apply pi2_conv. 1,2: eassumption. apply conv_refl. eapply validity_conv_left. exact hs.
        + apply hB2. eapply conv_trans. 1: exact hs. apply conv_sym. exact hy. }
    (* the whnfs of the terms convertible to [u] *)
    assert (hcase : ∀ x, Γ ⊢< lmax i j > x ≡ p : T →
      (∃ A1 B1 m1 m2, x ↘w pair i j A1 B1 m1 m2 ∧ Γ ⊢< i > m1 ≡ a : A ∧
        (∀ y, Γ ⊢< lmax i j > y ≡ p : Sigma i j A B → Γ ⊢< j > m2 ≡ b : B <[ (pi1 i j A B y) .. ]) ∧
        Γ ⊢< lsucc i > A ≡ A1 : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j) ∨
      (∃ s, x ↘w s ∧ whne s ∧ Γ ⊢< lmax i j > s ≡ p : Sigma i j A B)).
    { intros x hx.
      assert (hxS : Γ ⊢< lmax i j > x ≡ p : Sigma i j A B) by (eapply conv_conv ; eassumption).
      destruct (HW _ _ _ _ (ex_intro _ _ (conj hu hx))) as (w & hw).
      assert (hxw : Γ ⊢< lmax i j > x ≡ w : Sigma i j A B).
      { eapply red_w_nf_conv. 2: exact hw. eapply validity_conv_left. exact hxS. }
      destruct (whnf_sigma_cases _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hxw)
        (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) (proj2 hw))
        as [(i1 & j1 & A1 & B1 & m1 & m2 & ->) | hs].
      - left.
        destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hxw))
          as (<- & <- & hA1 & hB1 & _).
        destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ (validity_conv_left _ _ _ _ _ hxS) hw) as (hm1 & hm2).
        exists A1, B1, m1, m2. split. 1: exact hw. split. 2: split. 3: split. 3,4: assumption.
        + eapply conv_trans. 1: (apply conv_sym ; exact hm1). apply hp1. exact hxS.
        + intros y hy. eapply conv_trans. 2: exact (hp2' x y hxS hy). apply conv_sym.
          eapply conv_conv. 1: exact hm2. apply hB2.
          eapply conv_trans. 1: exact hxS. apply conv_sym. exact hy.
      - right. exists w. split. 1: exact hw. split. 1: exact hs.
        eapply conv_trans. 2: exact hxS. apply conv_sym. exact hxw. }
    pose proof (force_sig1 _ _ _ _ _ _ hL hTw) as hL1.
    assert (htS : Γ ⊢< lmax i j > t ≡ p : Sigma i j A B) by (eapply conv_conv ; eassumption).
    (* the second components, at the type given by [t] and other annotations *)
    assert (hsnd : ∀ A1 B1 x y, Γ ⊢< lsucc i > A ≡ A1 : Sort i → Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
      Γ ⊢< j > x ≡ b : B <[ (pi1 i j A B t) .. ] → Γ ⊢< j > y ≡ b : B <[ (pi1 i j A B t) .. ] →
      Ξ ⊩ x ≈ y : LSig2 L (pi1 i j A1 B1 t)).
    { intros A1 B1 x y hA1 hB1 hx hy. pose proof (hB3 t A1 B1 hA1 hB1 htS) as e.
      eapply (ih b ltac:(cbn ; lia)). 1: exact hr. 1: (eapply force_sig2 ; eassumption).
      - eapply nf_conv. 1: exact (hv2 t htS). exact e.
      - eapply conv_conv. 1: exact hx. exact e.
      - eapply conv_conv. 1: exact hy. exact e. }
    destruct (hcase t ht) as [(A1 & B1 & m1 & m2 & hw & hm1 & hm2 & hA1 & hB1) | (s & hw & hs & hsp)].
    all: destruct (hcase t' ht')
      as [(A1' & B1' & m1' & m2' & hw' & hm1' & hm2' & hA1' & hB1') | (s' & hw' & hs' & hs'p)].
    + eapply lz_pair. 1: exact hw. 1: exact hw'.
      * eapply (ih a ltac:(cbn ; lia)). 1: exact hr. 1: exact hL1. 1: exact hv1. 1: exact hm1. exact hm1'.
      * apply hsnd. 1,2: assumption. 1: exact (hm2 t htS). exact (hm2' t htS).
    + destruct (hann s' A1 B1 hA1 hB1 hs'p) as (hn1 & hn2).
      eapply lz_pair_ne. 1: exact hw. 1: exact hw'. 1: exact hs'.
      * eapply (ih a ltac:(cbn ; lia)). 1: exact hr. 1: exact hL1. 1: exact hv1. 1: exact hm1. exact hn1.
      * apply hsnd. 1,2: assumption. 1: exact (hm2 t htS). exact (hn2 t htS).
    + destruct (hann s A1' B1' hA1' hB1' hsp) as (hn1 & hn2).
      eapply lz_ne_pair. 1: exact hw. 1: exact hs. 1: exact hw'.
      * eapply (ih a ltac:(cbn ; lia)). 1: exact hr. 1: exact hL1. 1: exact hv1. 1: exact hn1. exact hm1'.
      * apply hsnd. 1,2: assumption. 1: exact (hn2 t htS). exact (hm2' t htS).
    + eapply lz_ne_sigma. 1: exact hw. 1: exact hw'. 1: exact hs. 1: exact hs'. 1: exact hL. 1: exact hTw.
      * eapply (ih a ltac:(cbn ; lia)). 1: exact hr. 1: constructor. 1: exact hv1.
        1: (apply hp1 ; exact hsp). apply hp1. exact hs'p.
      * eapply (ih b ltac:(cbn ; lia)). 1: exact hr. 1: constructor.
        1: exact (hv2 s hsp). 1: exact (hp2' s s hsp hsp). exact (hp2' s' s hs'p hsp).
  - (* neutral *)
    pose proof (ne_whne _ _ _ _ hn) as hsn0.
    destruct (neutral_type_whnf _ _ _ _ hT hT0) as (C & hTC & hC).
    pose proof (pos_or_whne_nonneg _ _ _ _ hT hT0) as hnn.
    destruct (whne_whnf _ _ _ _ _ hnn ht hsn0) as (s & hts & hsn).
    destruct (whne_whnf _ _ _ _ _ hnn ht' hsn0) as (s' & hts' & hs'n).
    pose proof (proj2 (head_cmp_whne _ _ _ hsn) hsn0) as hs.
    pose proof (proj2 (head_cmp_whne _ _ _ hs'n) hsn0) as hs'.
    destruct (lz_complete_ne _ _ _ _ hn ih Ξ s s' hr (head_cmp_whne_cmp _ _ _ hs hsn)
      (head_cmp_whne_cmp _ _ _ hs' hs'n)) as (LU & U & hlz & _).
    eapply lz_whne. 1: exact hts. 1: exact hts'. 1: exact hs. 1: exact hs'. 1: exact hL. 1: exact hTC.
    1: exact hC. exact hlz.
Qed.

(** Theorem 8.10: completeness of the term-first checker, assuming that every
  reduction-free normalisable term is weak head normalising. *)
Theorem lz_complete Γ l t t' T :
  rfn Γ l t T →
  Γ ⊢< l > t ≡ t' : T →
  lctx_of Γ ⊩ t ≈ t' : LT T.
Proof.
  intros (u & hu & htu) h.
  eapply (lz_complete_gen u). 2: constructor. 2: exact hu. 2: exact htu.
  - apply lrel_of. eapply validity_conv_ctx. exact h.
  - eapply conv_trans. 1: (apply conv_sym ; exact h). exact htu.
Qed.

(** The term-first checker succeeds whenever the type-first checker does, under the same
  assumption (Corollary 8.11). *)
Corollary lz_of_tf Γ l t t' T :
  Γ ⊢ t ≈ t' : T →
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  lctx_of Γ ⊩ t ≈ t' : LT T.
Proof.
  intros h ht ht'.
  destruct (proj1 tf_algo _ _ _ _ h) as (v & hv).
  destruct (algo_sound _ _ _ _ _ ht hv) as (hvnf & htv).
  apply lz_complete with (l := l).
  - exists v. split. all: assumption.
  - exact (tf_sound _ _ _ _ _ ht ht' h).
Qed.

End Completeness.

(** Without unit types, the term-first checker is complete on reduction-free normalisable
  terms (Corollary 8.11), by Theorem 8.9. *)
Corollary lz_complete_no_unit Γ l t t' T :
  unit_on = false →
  rfn Γ l t T →
  Γ ⊢< l > t ≡ t' : T →
  lctx_of Γ ⊩ t ≈ t' : LT T.
Proof.
  intros hoff. apply lz_complete.
  intros Γ' l' u U hu. eapply whn_no_unit. all: eassumption.
Qed.

End TermFirst.

End Make.
