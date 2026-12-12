(** * The term-first checker (Section 8.2, Figures 5 and 6)

  Lazy types and their forcing, the term-first checker, its soundness (Section 8), and
  its completeness (Section 8.2), from the completeness of the type-first checker,
  assuming that every reduction-free normalisable term is weak head normalising, which
  holds without unit types (Theorem 8.3). *)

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

(** ** Lazy types (Section 8.2)

  [Ldom L] and [Lcod L u] are the lazy types [dom(L)] and [cod(L,u)]. Forcing is a
  relation: [force L T] states that the forced type of [L] is [T]. *)

Inductive ltype : Type :=
| LT (T : term)
| Ldom (L : ltype)
| Lcod (L : ltype) (u : term).

Inductive force : ltype → term → Prop :=
| force_T T :
    force (LT T) T
| force_dom_pi L F i j A B :
    force L F →
    F ↘w Pi i j A B →
    force (Ldom L) A
| force_dom_sigma L F i j A B :
    force L F →
    F ↘w Sigma i j A B →
    force (Ldom L) A
| force_cod_pi L F i j A B u :
    force L F →
    F ↘w Pi i j A B →
    force (Lcod L u) (B <[ u .. ])
| force_cod_sigma L F i j A B u :
    force L F →
    F ↘w Sigma i j A B →
    force (Lcod L u) (B <[ u .. ]).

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
  | Ldom L => Ldom (lren ρ L)
  | Lcod L u => Lcod (lren ρ L) (ρ ⋅ u)
  end.

Definition lctx := list ltype.

(** [lvar Ξ x L]: the variable [x] has the lazy type [L] in [Ξ]. *)
Inductive lvar : lctx → nat → ltype → Prop :=
| lvar_O Ξ L : lvar (L :: Ξ) 0 (lren S L)
| lvar_S Ξ L L' x : lvar Ξ x L → lvar (L' :: Ξ) (S x) (lren S L).

(** *** Forcing and renamings *)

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
  - eapply force_dom_pi. 1: eauto. eapply (red_w_nf_ren ρ) in H. exact H.
  - eapply force_dom_sigma. 1: eauto. eapply (red_w_nf_ren ρ) in H. exact H.
  - rewrite <- ren_subst1. eapply force_cod_pi. 1: eauto. eapply (red_w_nf_ren ρ) in H. exact H.
  - rewrite <- ren_subst1. eapply force_cod_sigma. 1: eauto. eapply (red_w_nf_ren ρ) in H. exact H.
Qed.

(** The forced type of [cod(L, x)], under the binder [x], is the codomain itself. *)
Lemma force_cod_var_pi L T i j A B :
  force L T →
  T ↘w Pi i j A B →
  force (Lcod (lren S L) (var 0)) B.
Proof.
  intros hL hT. rewrite <- (ren_up_subst_var0 B).
  eapply force_cod_pi. 1: (apply force_ren ; eassumption).
  apply (red_w_nf_ren S) in hT. exact hT.
Qed.

Lemma force_cod_var_sigma L T i j A B :
  force L T →
  T ↘w Sigma i j A B →
  force (Lcod (lren S L) (var 0)) B.
Proof.
  intros hL hT. rewrite <- (ren_up_subst_var0 B).
  eapply force_cod_sigma. 1: (apply force_ren ; eassumption).
  apply (red_w_nf_ren S) in hT. exact hT.
Qed.

(** ** The checker (Figures 5 and 6)

  [Ξ ⊩ t ≈ t' : L] means that the term-first checker accepts [t] and [t'] at the lazy
  type [L], in the context of lazy types [Ξ], and [Ξ ⊩ S ≈ne S' : L] that it accepts the
  whnes [S] and [S'], synthesising the lazy type [L] from [S]. The lazy types named in
  the premises of the paper ([L₁ := dom(L)], [L₂ := cod(L, x)], [L₃]) are inlined; the
  forced types annotating the expansions are premises of the rules, which the checker
  never computes. In the rules for abstractions, the fresh variable is [var 0], and the
  terms are weakened. *)

Reserved Notation "Ξ ⊩ t ≈ u : L" (at level 50, t, u, L at next level).
Reserved Notation "Ξ ⊩ t ≈ne u : L" (at level 50, t, u, L at next level).

Inductive lz : lctx → term → term → ltype → Prop :=
| lz_lam Ξ L t t' i j A B m i' j' A' B' m' :
    t ↘w lam i j A B m →
    t' ↘w lam i' j' A' B' m' →
    (Ldom L :: Ξ) ⊩ m ≈ m' : Lcod (lren S L) (var 0) →
    Ξ ⊩ t ≈ t' : L
| lz_lam_ne Ξ L t t' i j A B m s' F1 F2 :
    t ↘w lam i j A B m →
    t' ↘w s' →
    whne s' →
    force (Ldom L) F1 →
    force (Lcod (lren S L) (var 0)) F2 →
    (Ldom L :: Ξ) ⊩ m ≈ app i j (S ⋅ F1) (up_ren S ⋅ F2) (S ⋅ s') (var 0) : Lcod (lren S L) (var 0) →
    Ξ ⊩ t ≈ t' : L
| lz_ne_lam Ξ L t t' s i' j' A' B' m' F1 F2 :
    t ↘w s →
    whne s →
    t' ↘w lam i' j' A' B' m' →
    force (Ldom L) F1 →
    force (Lcod (lren S L) (var 0)) F2 →
    (Ldom L :: Ξ) ⊩ app i' j' (S ⋅ F1) (up_ren S ⋅ F2) (S ⋅ s) (var 0) ≈ m' : Lcod (lren S L) (var 0) →
    Ξ ⊩ t ≈ t' : L
| lz_pair Ξ L t t' i j A B m1 m2 i' j' A' B' m1' m2' F1 F2 :
    t ↘w pair i j A B m1 m2 →
    t' ↘w pair i' j' A' B' m1' m2' →
    force (Ldom L) F1 →
    force (Lcod (lren S L) (var 0)) F2 →
    Ξ ⊩ m1 ≈ m1' : Ldom L →
    Ξ ⊩ m2 ≈ m2' : Lcod L (pi1 i j F1 F2 t) →
    Ξ ⊩ t ≈ t' : L
| lz_pair_ne Ξ L t t' i j A B m1 m2 s' F1 F2 :
    t ↘w pair i j A B m1 m2 →
    t' ↘w s' →
    whne s' →
    force (Ldom L) F1 →
    force (Lcod (lren S L) (var 0)) F2 →
    Ξ ⊩ m1 ≈ pi1 i j F1 F2 s' : Ldom L →
    Ξ ⊩ m2 ≈ pi2 i j F1 F2 s' : Lcod L (pi1 i j F1 F2 t) →
    Ξ ⊩ t ≈ t' : L
| lz_ne_pair Ξ L t t' s i' j' A' B' m1' m2' F1 F2 :
    t ↘w s →
    whne s →
    t' ↘w pair i' j' A' B' m1' m2' →
    force (Ldom L) F1 →
    force (Lcod (lren S L) (var 0)) F2 →
    Ξ ⊩ pi1 i' j' F1 F2 s ≈ m1' : Ldom L →
    Ξ ⊩ pi2 i' j' F1 F2 s ≈ m2' : Lcod L (pi1 i' j' F1 F2 t) →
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
    (LT A :: Ξ) ⊩ B ≈ B' : LT (Sort j) →
    Ξ ⊩ t ≈ t' : L
| lz_sigma_ty Ξ L t t' i j A B A' B' :
    t ↘w Sigma i j A B →
    t' ↘w Sigma i j A' B' →
    Ξ ⊩ A ≈ A' : LT (Sort i) →
    (LT A :: Ξ) ⊩ B ≈ B' : LT (Sort j) →
    Ξ ⊩ t ≈ t' : L
| lz_ne_pi Ξ L t t' s s' F i j A B :
    t ↘w s →
    t' ↘w s' →
    whne s →
    whne s' →
    force L F →
    F ↘w Pi i j A B →
    (LT A :: Ξ) ⊩ app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ s) (var 0)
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
| lz_var Ξ x L :
    lvar Ξ x L →
    Ξ ⊩ var x ≈ne var x : L
| lz_app Ξ i j A B i' j' A' B' m m' q q' U :
    Ξ ⊩ m ≈ne m' : U →
    Ξ ⊩ q ≈ q' : Ldom U →
    Ξ ⊩ app i j A B m q ≈ne app i' j' A' B' m' q' : Lcod U q
| lz_pi1 Ξ i j A B i' j' A' B' m m' U :
    Ξ ⊩ m ≈ne m' : U →
    Ξ ⊩ pi1 i j A B m ≈ne pi1 i' j' A' B' m' : Ldom U
| lz_pi2 Ξ i j A B i' j' A' B' m m' U F1 F2 :
    Ξ ⊩ m ≈ne m' : U →
    force (Ldom U) F1 →
    force (Lcod (lren S U) (var 0)) F2 →
    Ξ ⊩ pi2 i j A B m ≈ne pi2 i' j' A' B' m' : Lcod U (pi1 i j F1 F2 m)
| lz_rec Ξ l P P' m m' a a' b b' U :
    Ξ ⊩ m ≈ne m' : U →
    (LT Nat :: Ξ) ⊩ P ≈ P' : LT (Sort l) →
    Ξ ⊩ a ≈ a' : LT (P <[ zero .. ]) →
    (LT P :: LT Nat :: Ξ) ⊩ b ≈ b' : LT (P <[ psucc ]) →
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
    lrel (L :: Ξ) (Γ ,, (l , A)).

(** The context of lazy types of a context *)
Definition lctx_of (Γ : ctx) : lctx := map (λ d, LT (snd d)) Γ.

Section TermFirst.

Context `{HI : Injectivity}.

Lemma lrel_of Γ :
  ⊢ Γ →
  lrel (lctx_of Γ) Γ.
Proof.
  intros hΓ. induction hΓ. all: cbn. 1: constructor.
  econstructor. 1: assumption. 1: constructor. apply conv_refl. assumption.
Qed.

Lemma lrel_var_sound Ξ Γ x L :
  lrel Ξ Γ →
  lvar Ξ x L →
  ∃ l A A0, Γ ∋< l > x : A ∧ force L A0 ∧ Γ ⊢< lsucc l > A0 ≡ A : Sort l.
Proof.
  intros hr hx. induction hx in Γ, hr |- *.
  all: inversion hr as [ | ? Γ0 ? l0 A1 A2 hr' hL hA ]. all: subst.
  - exists l0, (S ⋅ A1), (S ⋅ A2). split. 2: split.
    + constructor.
    + apply force_ren. assumption.
    + eapply conv_weak in hA. 2: (eapply validity_conv_right ; exact hA). exact hA.
  - destruct (IHhx _ hr') as (l & A & A0 & hx' & hL' & hA0).
    exists l, (S ⋅ A), (S ⋅ A0). split. 2: split.
    + constructor. assumption.
    + apply force_ren. assumption.
    + eapply conv_weak in hA0. 2: (eapply validity_conv_right ; exact hA). exact hA0.
Qed.

Lemma lrel_var_complete Ξ Γ x l A :
  lrel Ξ Γ →
  Γ ∋< l > x : A →
  ∃ L A0, lvar Ξ x L ∧ force L A0 ∧ Γ ⊢< lsucc l > A0 ≡ A : Sort l.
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
    + econstructor. 1: exact hr. 1: (eapply force_dom_pi ; eassumption). apply conv_refl. assumption.
    + eapply force_cod_var_pi. all: eassumption.
    + eapply validity_conv_right. exact hm.
    + eapply validity_conv_right. exact hm'.
  - (* abstraction and whne *)
    intros Ξ L t t' i j A B m s' F1 F2 hw hw' hs' hF1 hF2 h ih Γ l T hr hL ht ht'.
    destruct (lam_type _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (force_det _ _ _ hF1 (force_dom_pi _ _ _ _ _ _ hL hT)) as eF1.
    pose proof (force_det _ _ _ hF2 (force_cod_var_pi _ _ _ _ _ _ hL hT)) as eF2. subst A0 B0.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
    assert (htP : Γ ⊢< lmax i j > t : Pi i j F1 F2) by (eapply type_conv ; eassumption).
    assert (htP' : Γ ⊢< lmax i j > t' : Pi i j F1 F2) by (eapply type_conv ; eassumption).
    pose proof (ebody_whnf_lam _ _ _ _ _ _ _ _ _ _ _ htP hw) as hm.
    pose proof (ebody_conv _ _ _ _ _ _ _ (red_w_nf_conv _ _ _ _ _ htP' hw')) as hs.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_pi_ext. 1,2: assumption.
    eapply conv_trans. 1: exact hm.
    eapply conv_trans. 2: (apply conv_sym ; exact hs).
    eapply ih.
    + econstructor. 1: exact hr. 1: exact hF1. apply conv_refl.
      eapply validity_conv_left. eapply pi_inj. apply conv_refl. eapply validity_conv_right. exact hTP.
    + exact hF2.
    + eapply validity_conv_right. exact hm.
    + eapply validity_conv_right. exact hs.
  - (* whne and abstraction *)
    intros Ξ L t t' s i' j' A' B' m' F1 F2 hw hs hw' hF1 hF2 h ih Γ l T hr hL ht ht'.
    destruct (lam_type _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht' hw')) as (-> & A0 & B0 & hT).
    pose proof (force_det _ _ _ hF1 (force_dom_pi _ _ _ _ _ _ hL hT)) as eF1.
    pose proof (force_det _ _ _ hF2 (force_cod_var_pi _ _ _ _ _ _ hL hT)) as eF2. subst A0 B0.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
    assert (htP : Γ ⊢< lmax i' j' > t : Pi i' j' F1 F2) by (eapply type_conv ; eassumption).
    assert (htP' : Γ ⊢< lmax i' j' > t' : Pi i' j' F1 F2) by (eapply type_conv ; eassumption).
    pose proof (ebody_whnf_lam _ _ _ _ _ _ _ _ _ _ _ htP' hw') as hm'.
    pose proof (ebody_conv _ _ _ _ _ _ _ (red_w_nf_conv _ _ _ _ _ htP hw)) as hs'.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_pi_ext. 1,2: assumption.
    eapply conv_trans. 1: exact hs'.
    eapply conv_trans. 2: (apply conv_sym ; exact hm').
    eapply ih.
    + econstructor. 1: exact hr. 1: exact hF1. apply conv_refl.
      eapply validity_conv_left. eapply pi_inj. apply conv_refl. eapply validity_conv_right. exact hTP.
    + exact hF2.
    + eapply validity_conv_right. exact hs'.
    + eapply validity_conv_right. exact hm'.
  - (* pairs *)
    intros Ξ L t t' i j A B m1 m2 i' j' A' B' m1' m2' F1 F2 hw hw' hF1 hF2 h1 ih1 h2 ih2 Γ l T hr hL ht ht'.
    destruct (pair_type _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (force_det _ _ _ hF1 (force_dom_sigma _ _ _ _ _ _ hL hT)) as eF1.
    pose proof (force_det _ _ _ hF2 (force_cod_var_sigma _ _ _ _ _ _ hL hT)) as eF2. subst A0 B0.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< lmax i j > t : Sigma i j F1 F2) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< lmax i j > t' : Sigma i j F1 F2) by (eapply type_conv ; eassumption).
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS hw) as (hm1 & hm2).
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS' hw') as (hm1' & hm2').
    assert (e1 : Γ ⊢< i > m1 ≡ m1' : F1).
    { eapply ih1. 1: exact hr. 1: exact hF1.
      all: eapply validity_conv_right ; eassumption. }
    assert (e11 : Γ ⊢< i > pi1 i j F1 F2 t ≡ pi1 i j F1 F2 t' : F1).
    { eapply conv_trans. 1: exact hm1. eapply conv_trans. 1: exact e1. apply conv_sym. exact hm1'. }
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA0 & hB0).
    assert (hBB : Γ ⊢< lsucc j > F2 <[ (pi1 i j F1 F2 t') .. ] ≡ F2 <[ (pi1 i j F1 F2 t) .. ] : Sort j).
    { eapply conv_subst1. 1: (apply conv_refl ; exact hB0). apply conv_sym. exact e11. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_sigma_ext. 1-3: assumption.
    eapply conv_trans. 1: exact hm2.
    eapply conv_trans. 2: (apply conv_sym ; eapply conv_conv ; [ exact hm2' | exact hBB ]).
    eapply ih2. 1: exact hr.
    + eapply force_cod_sigma. all: eassumption.
    + eapply validity_conv_right. exact hm2.
    + eapply validity_conv_right. eapply conv_conv. 1: exact hm2'. exact hBB.
  - (* pair and whne *)
    intros Ξ L t t' i j A B m1 m2 s' F1 F2 hw hw' hs' hF1 hF2 h1 ih1 h2 ih2 Γ l T hr hL ht ht'.
    destruct (pair_type _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (force_det _ _ _ hF1 (force_dom_sigma _ _ _ _ _ _ hL hT)) as eF1.
    pose proof (force_det _ _ _ hF2 (force_cod_var_sigma _ _ _ _ _ _ hL hT)) as eF2. subst A0 B0.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< lmax i j > t : Sigma i j F1 F2) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< lmax i j > t' : Sigma i j F1 F2) by (eapply type_conv ; eassumption).
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA0 & hB0).
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS hw) as (hm1 & hm2).
    pose proof (red_w_nf_conv _ _ _ _ _ htS' hw') as hts'.
    assert (hp1 : Γ ⊢< i > pi1 i j F1 F2 t' ≡ pi1 i j F1 F2 s' : F1).
    { econstructor. 1: exact hA0. 1,2: apply conv_refl ; assumption. exact hts'. }
    assert (hp2 : Γ ⊢< j > pi2 i j F1 F2 t' ≡ pi2 i j F1 F2 s' : F2 <[ (pi1 i j F1 F2 t') .. ]).
    { econstructor. 1: exact hA0. 1,2: apply conv_refl ; assumption. exact hts'. }
    assert (e1 : Γ ⊢< i > m1 ≡ pi1 i j F1 F2 s' : F1).
    { eapply ih1. 1: exact hr. 1: exact hF1.
      all: eapply validity_conv_right ; eassumption. }
    assert (e11 : Γ ⊢< i > pi1 i j F1 F2 t ≡ pi1 i j F1 F2 t' : F1).
    { eapply conv_trans. 1: exact hm1. eapply conv_trans. 1: exact e1. apply conv_sym. exact hp1. }
    assert (hBB : Γ ⊢< lsucc j > F2 <[ (pi1 i j F1 F2 t') .. ] ≡ F2 <[ (pi1 i j F1 F2 t) .. ] : Sort j).
    { eapply conv_subst1. 1: (apply conv_refl ; exact hB0). apply conv_sym. exact e11. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_sigma_ext. 1-3: assumption.
    eapply conv_trans. 1: exact hm2.
    eapply conv_trans. 2: (apply conv_sym ; eapply conv_conv ; [ exact hp2 | exact hBB ]).
    eapply ih2. 1: exact hr.
    + eapply force_cod_sigma. all: eassumption.
    + eapply validity_conv_right. exact hm2.
    + eapply validity_conv_right. eapply conv_conv. 1: exact hp2. exact hBB.
  - (* whne and pair *)
    intros Ξ L t t' s i' j' A' B' m1' m2' F1 F2 hw hs hw' hF1 hF2 h1 ih1 h2 ih2 Γ l T hr hL ht ht'.
    destruct (pair_type _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht' hw')) as (-> & A0 & B0 & hT).
    pose proof (force_det _ _ _ hF1 (force_dom_sigma _ _ _ _ _ _ hL hT)) as eF1.
    pose proof (force_det _ _ _ hF2 (force_cod_var_sigma _ _ _ _ _ _ hL hT)) as eF2. subst A0 B0.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< lmax i' j' > t : Sigma i' j' F1 F2) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< lmax i' j' > t' : Sigma i' j' F1 F2) by (eapply type_conv ; eassumption).
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA0 & hB0).
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS' hw') as (hm1' & hm2').
    pose proof (red_w_nf_conv _ _ _ _ _ htS hw) as hts.
    assert (hp1 : Γ ⊢< i' > pi1 i' j' F1 F2 t ≡ pi1 i' j' F1 F2 s : F1).
    { econstructor. 1: exact hA0. 1,2: apply conv_refl ; assumption. exact hts. }
    assert (hp2 : Γ ⊢< j' > pi2 i' j' F1 F2 t ≡ pi2 i' j' F1 F2 s : F2 <[ (pi1 i' j' F1 F2 t) .. ]).
    { econstructor. 1: exact hA0. 1,2: apply conv_refl ; assumption. exact hts. }
    assert (e1 : Γ ⊢< i' > pi1 i' j' F1 F2 s ≡ m1' : F1).
    { eapply ih1. 1: exact hr. 1: exact hF1.
      all: eapply validity_conv_right ; eassumption. }
    assert (e11 : Γ ⊢< i' > pi1 i' j' F1 F2 t ≡ pi1 i' j' F1 F2 t' : F1).
    { eapply conv_trans. 1: exact hp1. eapply conv_trans. 1: exact e1. apply conv_sym. exact hm1'. }
    assert (hBB : Γ ⊢< lsucc j' > F2 <[ (pi1 i' j' F1 F2 t') .. ] ≡ F2 <[ (pi1 i' j' F1 F2 t) .. ] : Sort j').
    { eapply conv_subst1. 1: (apply conv_refl ; exact hB0). apply conv_sym. exact e11. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_sigma_ext. 1-3: assumption.
    eapply conv_trans. 1: exact hp2.
    eapply conv_trans. 2: (apply conv_sym ; eapply conv_conv ; [ exact hm2' | exact hBB ]).
    eapply ih2. 1: exact hr.
    + eapply force_cod_sigma. all: eassumption.
    + eapply validity_conv_right. exact hp2.
    + eapply validity_conv_right. eapply conv_conv. 1: exact hm2'. exact hBB.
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
    intros Ξ x L hx Γ l T l' T' hr hS hS'.
    destruct (lrel_var_sound _ _ _ _ hr hx) as (l0 & A & A0 & hx' & hL & hA).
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
    { eapply ihq. 1: exact hr. 1: (eapply force_dom_pi ; eassumption).
      - eapply type_conv. 1: eassumption. apply conv_sym. assumption.
      - eapply type_conv. 1: eassumption. apply conv_sym. eapply conv_trans. 1: eassumption.
        exact hAA'. }
    exists (B0 <[ q .. ]). split. 2: split.
    + eapply force_cod_pi. all: eassumption.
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
    + eapply force_dom_sigma. all: eassumption.
    + eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. all: eassumption.
  - (* second projection *)
    intros Ξ i j A B i' j' A' B' m m' U F1 F2 hm ihm hF1 hF2 Γ l T l' T' hr hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ _ hr t_Wt t_Wt0) as (U0 & hU & hUP & hmm').
    destruct (whnf_sigma _ _ _ _ _ _ _ hUP) as (A0 & B0 & hUw & hA0 & hB0).
    pose proof (force_det _ _ _ hF1 (force_dom_sigma _ _ _ _ _ _ hU hUw)) as eF1.
    pose proof (force_det _ _ _ hF2 (force_cod_var_sigma _ _ _ _ _ _ hU hUw)) as eF2. subst A0 B0.
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    assert (hp : Γ ⊢< i > pi1 i j A B m ≡ pi1 i j F1 F2 m : A).
    { econstructor. 1: assumption. 1: (apply conv_sym ; exact hA0).
      - apply conv_sym. eapply conv_conv_ext. 1: exact hB0. exact hA0.
      - apply conv_refl. assumption. }
    exists (F2 <[ (pi1 i j F1 F2 m) .. ]). split. 2: split.
    + eapply force_cod_sigma. all: eassumption.
    + eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1. 1: exact hB0.
      apply conv_sym. eapply conv_conv. 1: exact hp. apply conv_sym. exact hA0.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. all: eassumption.
  - (* recursor *)
    intros Ξ k P P' m m' a a' b b' U hm ihm hP ihP ha iha hb ihb Γ l T l' T' hr hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ _ hr t_Wt t_Wt0) as (U0 & _ & _ & hmm').
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eassumption).
    assert (hrN : lrel (LT Nat :: Ξ) (Γ ,, (lzero , Nat))).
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

(** ** Completeness (Section 8.2)

  From the completeness of the type-first checker, assuming that every reduction-free
  normalisable term is weak head normalising (Theorem 8.3, Question 8.6). The induction
  on the derivation of the type-first checker is stated up to conversion: the terms, the
  lazy types and the context of lazy types of the term-first checker are convertible to
  the ones of the type-first checker, but not equal in general, since the two checkers
  read the types of subterms from different, convertible, terms. *)

Definition rfn_whn := ∀ Γ l t T, rfn Γ l t T → whn t.

Lemma tf_ne_whne Γ S S' U :
  Γ ⊢ S ≈ne S' : U →
  whne S ∧ whne S'.
Proof.
  intros h. induction h. all: split. all: try constructor. all: tauto.
Qed.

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

Section Completeness.

Context (HW : rfn_whn).

Lemma whn_conv_tf Γ l t t' T t0 :
  Γ ⊢ t ≈ t' : T →
  Γ ⊢< l > t : T →
  Γ ⊢< l > t0 ≡ t : T →
  whn t0.
Proof.
  intros h ht ht0.
  destruct (proj1 tf_algo _ _ _ _ h) as (v & hv).
  destruct (algo_sound _ _ _ _ _ ht hv) as (hvnf & htv).
  eapply HW. exists v. split. 1: eassumption. eapply conv_trans. all: eassumption.
Qed.

Lemma lz_of_tf :
  (∀ Γ t t' T, Γ ⊢ t ≈ t' : T → ∀ l Ξ L T0 t0 t0',
    Γ ⊢< l > t : T → Γ ⊢< l > t' : T → lrel Ξ Γ → force L T0 →
    Γ ⊢< lsucc l > T0 ≡ T : Sort l → Γ ⊢< l > t0 ≡ t : T → Γ ⊢< l > t0' ≡ t' : T →
    Ξ ⊩ t0 ≈ t0' : L) ∧
  (∀ Γ S S' U, Γ ⊢ S ≈ne S' : U → ∀ l T l' T' Ξ S0 S0',
    Γ ⊢< l > S : T → Γ ⊢< l' > S' : T' → lrel Ξ Γ →
    Γ ⊢ S0 ∼ne S → Γ ⊢ S0' ∼ne S' →
    ∃ LU U0, Ξ ⊩ S0 ≈ne S0' : LU ∧ force LU U0 ∧ Γ ⊢< lsucc l > U0 ≡ U : Sort l).
Proof.
  apply tf_mutind.
  - (* Π *)
    intros Γ T i j A B t t' hT h ih l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (tf_pi _ _ _ _ _ _ _ _ hT h) as htf.
    pose proof (tf_sound _ _ _ _ _ ht ht' htf) as htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
    destruct (pi_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTP)) as (-> & hA & hB).
    assert (htP : Γ ⊢< lmax i j > t : Pi i j A B) by (eapply type_conv ; eassumption).
    assert (ht'P : Γ ⊢< lmax i j > t' : Pi i j A B) by (eapply type_conv ; eassumption).
    assert (ht0P : Γ ⊢< lmax i j > t0 ≡ t : Pi i j A B) by (eapply conv_conv ; eassumption).
    assert (ht0'P : Γ ⊢< lmax i j > t0' ≡ t' : Pi i j A B) by (eapply conv_conv ; eassumption).
    destruct (whnf_pi _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ hT0 hTP)) as (A0 & B0 & hT0w & hA0 & hB0).
    assert (hB0A : Γ ,, (i , A) ⊢< lsucc j > B0 ≡ B : Sort j) by (eapply conv_conv_ext ; eassumption).
    destruct (whn_conv_tf _ _ _ _ _ _ htf ht ht0) as (w0 & hw0).
    destruct (whn_conv_tf _ _ _ _ _ t0' htf ht) as (w0' & hw0').
    { eapply conv_trans. 1: exact ht0'. apply conv_sym. exact htt'. }
    assert (hw0P : Γ ⊢< lmax i j > t0 ≡ w0 : Pi i j A B).
    { eapply red_w_nf_conv. 2: exact hw0. eapply validity_conv_left. exact ht0P. }
    assert (hw0'P : Γ ⊢< lmax i j > t0' ≡ w0' : Pi i j A B).
    { eapply red_w_nf_conv. 2: exact hw0'. eapply validity_conv_left. exact ht0'P. }
    pose proof (ebody_conv _ _ _ _ _ _ _ ht0P) as he0.
    pose proof (ebody_conv _ _ _ _ _ _ _ ht0'P) as he0'.
    assert (hrx : lrel (Ldom L :: Ξ) (Γ ,, (i , A))).
    { econstructor. 1: exact hr. 1: (eapply force_dom_pi ; eassumption). exact hA0. }
    assert (hrx' : lrel (LT A0 :: Ξ) (Γ ,, (i , A))).
    { econstructor. 1: exact hr. 1: constructor. exact hA0. }
    pose proof (force_cod_var_pi _ _ _ _ _ _ hL hT0w) as hL2.
    assert (hlam : ∀ w u i' j' A' B' m, u ↘w w → Γ ⊢< lmax i j > u : Pi i j A B →
      w = lam i' j' A' B' m → i' = i ∧ j' = j ∧ Γ ,, (i , A) ⊢< j > ebody i j A B u ≡ m : B).
    { intros w u i' j' A' B' m hw hu ->.
      destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ hu hw)) as (<- & <- & _).
      split. 1: reflexivity. split. 1: reflexivity.
      eapply ebody_whnf_lam. all: eassumption. }
    assert (hne : ∀ w u u', Γ ⊢< lmax i j > u ≡ u' : Pi i j A B → Γ ⊢< lmax i j > u ≡ w : Pi i j A B →
      Γ ,, (i , A) ⊢< j > ebody i j A0 B0 w ≡ ebody i j A B u' : B).
    { intros w u u' huu' huw. apply conv_sym. apply ebody_conv_annot.
      - apply conv_sym. assumption.
      - apply conv_sym. assumption.
      - eapply conv_trans. 2: exact huw. apply conv_sym. assumption. }
    destruct (whnf_pi_cases _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hw0P)
      (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hTP)) (proj2 hw0))
      as [(i1 & j1 & A1 & B1 & m & e) | hs0].
    all: destruct (whnf_pi_cases _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hw0'P)
      (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hTP)) (proj2 hw0'))
      as [(i1' & j1' & A1' & B1' & m' & e') | hs0'].
    + destruct (hlam _ _ _ _ _ _ _ hw0 (validity_conv_left _ _ _ _ _ ht0P) e) as (-> & -> & hm).
      destruct (hlam _ _ _ _ _ _ _ hw0' (validity_conv_left _ _ _ _ _ ht0'P) e') as (-> & -> & hm').
      subst. eapply lz_lam. 1,2: eassumption.
      eapply ih. 1,2: (apply ebody_typing ; assumption). 1,2: eassumption. 1: exact hB0A.
      * eapply conv_trans. 1: (apply conv_sym ; exact hm). exact he0.
      * eapply conv_trans. 1: (apply conv_sym ; exact hm'). exact he0'.
    + destruct (hlam _ _ _ _ _ _ _ hw0 (validity_conv_left _ _ _ _ _ ht0P) e) as (-> & -> & hm).
      subst. eapply lz_lam_ne. 1-3: eassumption.
      1: (eapply force_dom_pi ; eassumption). 1: exact hL2.
      eapply ih. 1,2: (apply ebody_typing ; assumption). 1,2: eassumption. 1: exact hB0A.
      * eapply conv_trans. 1: (apply conv_sym ; exact hm). exact he0.
      * exact (hne _ _ _ ht0'P hw0'P).
    + destruct (hlam _ _ _ _ _ _ _ hw0' (validity_conv_left _ _ _ _ _ ht0'P) e') as (-> & -> & hm').
      subst. eapply lz_ne_lam. 1-3: eassumption.
      1: (eapply force_dom_pi ; eassumption). 1: exact hL2.
      eapply ih. 1,2: (apply ebody_typing ; assumption). 1,2: eassumption. 1: exact hB0A.
      * exact (hne _ _ _ ht0P hw0P).
      * eapply conv_trans. 1: (apply conv_sym ; exact hm'). exact he0'.
    + eapply lz_ne_pi. 1-6: eassumption.
      eapply ih. 1,2: (apply ebody_typing ; assumption). 1: exact hrx'. 1: constructor. 1: exact hB0A.
      * exact (hne _ _ _ ht0P hw0P).
      * exact (hne _ _ _ ht0'P hw0'P).
  - (* Σ *)
    intros Γ T i j A B t t' hT h1 ih1 h2 ih2 l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (tf_sigma _ _ _ _ _ _ _ _ hT h1 h2) as htf.
    pose proof (tf_sound _ _ _ _ _ ht ht' htf) as htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (-> & hA & hB).
    assert (htS : Γ ⊢< lmax i j > t : Sigma i j A B) by (eapply type_conv ; eassumption).
    assert (ht'S : Γ ⊢< lmax i j > t' : Sigma i j A B) by (eapply type_conv ; eassumption).
    assert (htt'S : Γ ⊢< lmax i j > t' ≡ t : Sigma i j A B) by (apply conv_sym ; eapply conv_conv ; eassumption).
    assert (ht0S : Γ ⊢< lmax i j > t0 ≡ t : Sigma i j A B) by (eapply conv_conv ; eassumption).
    assert (ht0'S : Γ ⊢< lmax i j > t0' ≡ t' : Sigma i j A B) by (eapply conv_conv ; eassumption).
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ hT0 hTS)) as (A0 & B0 & hT0w & hA0 & hB0).
    destruct (whn_conv_tf _ _ _ _ _ _ htf ht ht0) as (w0 & hw0).
    destruct (whn_conv_tf _ _ _ _ _ t0' htf ht) as (w0' & hw0').
    { eapply conv_trans. 1: exact ht0'. apply conv_sym. exact htt'. }
    assert (hw0S : Γ ⊢< lmax i j > t0 ≡ w0 : Sigma i j A B).
    { eapply red_w_nf_conv. 2: exact hw0. eapply validity_conv_left. exact ht0S. }
    assert (hw0'S : Γ ⊢< lmax i j > t0' ≡ w0' : Sigma i j A B).
    { eapply red_w_nf_conv. 2: exact hw0'. eapply validity_conv_left. exact ht0'S. }
    pose proof (force_cod_var_sigma _ _ _ _ _ _ hL hT0w) as hL2.
    pose proof (force_dom_sigma _ _ _ _ _ _ hL hT0w) as hL1.
    (* the first projections, at [A] *)
    assert (hp1 : ∀ u u', Γ ⊢< lmax i j > u ≡ u' : Sigma i j A B →
      Γ ⊢< i > pi1 i j A0 B0 u ≡ pi1 i j A B u' : A).
    { intros u u' huu'. apply conv_sym. apply pi1_conv.
      - apply conv_sym. assumption.
      - apply conv_sym. eapply conv_conv_ext. all: eassumption.
      - apply conv_sym. assumption. }
    (* the types of the second components *)
    assert (hB1 : ∀ u u', Γ ⊢< lmax i j > u ≡ u' : Sigma i j A B →
      Γ ⊢< lsucc j > B0 <[ (pi1 i j A0 B0 u) .. ] ≡ B <[ (pi1 i j A B u') .. ] : Sort j).
    { intros u u' huu'. eapply conv_subst1. 1: exact hB0.
      eapply conv_conv. 1: (apply hp1 ; exact huu'). apply conv_sym. assumption. }
    assert (hB2 : ∀ u u', Γ ⊢< lmax i j > u ≡ u' : Sigma i j A B →
      Γ ⊢< lsucc j > B <[ (pi1 i j A B u) .. ] ≡ B <[ (pi1 i j A B u') .. ] : Sort j).
    { intros u u' huu'. eapply conv_subst1. 1: (apply conv_refl ; exact hB).
      apply pi1_conv. 1,2: apply conv_refl ; assumption. assumption. }
    (* the second projections, at [B[π₁ t]] *)
    assert (hp2 : ∀ u u', Γ ⊢< lmax i j > u ≡ u' : Sigma i j A B →
      Γ ⊢< lmax i j > u' ≡ t : Sigma i j A B →
      Γ ⊢< j > pi2 i j A0 B0 u ≡ pi2 i j A B u' : B <[ (pi1 i j A B t) .. ]).
    { intros u u' huu' hu't. apply conv_sym.
      eapply conv_conv. 2: (apply hB2 ; exact hu't).
      apply pi2_conv.
      - apply conv_sym. assumption.
      - apply conv_sym. eapply conv_conv_ext. all: eassumption.
      - apply conv_sym. assumption. }
    assert (hpair : ∀ w u u' i1 j1 A1 B1 m1 m2, u ↘w w → Γ ⊢< lmax i j > u ≡ u' : Sigma i j A B →
      Γ ⊢< lmax i j > u' ≡ t : Sigma i j A B → w = pair i1 j1 A1 B1 m1 m2 →
      i1 = i ∧ j1 = j ∧ Γ ⊢< i > m1 ≡ pi1 i j A B u' : A ∧
      Γ ⊢< j > m2 ≡ pi2 i j A B u' : B <[ (pi1 i j A B t) .. ]).
    { intros w u u' i1 j1 A1 B1 m1 m2 hw huu' hu't ->.
      pose proof (validity_conv_left _ _ _ _ _ huu') as hu.
      destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ hu hw)) as (<- & <- & _).
      destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ hu hw) as (hm1 & hm2).
      split. 1: reflexivity. split. 1: reflexivity. split.
      - eapply conv_trans. 1: (apply conv_sym ; exact hm1).
        apply pi1_conv. 1,2: apply conv_refl ; assumption. assumption.
      - eapply conv_conv. 2: exact (hB2 _ _ (conv_trans _ _ _ _ _ _ huu' hu't)).
        eapply conv_trans. 1: (apply conv_sym ; exact hm2).
        apply pi2_conv. 1,2: apply conv_refl ; assumption. assumption. }
    assert (hne : ∀ w u u', Γ ⊢< lmax i j > u ≡ u' : Sigma i j A B →
      Γ ⊢< lmax i j > u' ≡ t : Sigma i j A B → Γ ⊢< lmax i j > u ≡ w : Sigma i j A B →
      Γ ⊢< i > pi1 i j A0 B0 w ≡ pi1 i j A B u' : A ∧
      Γ ⊢< j > pi2 i j A0 B0 w ≡ pi2 i j A B u' : B <[ (pi1 i j A B t) .. ]).
    { intros w u u' huu' hu't huw.
      assert (hwu' : Γ ⊢< lmax i j > w ≡ u' : Sigma i j A B).
      { eapply conv_trans. 2: exact huu'. apply conv_sym. assumption. }
      split. 1: (apply hp1 ; assumption). apply hp2. all: assumption. }
    assert (hty1 : ∀ u, Γ ⊢< lmax i j > u ≡ t : Sigma i j A B →
      Γ ⊢< lsucc j > B0 <[ (pi1 i j A0 B0 u) .. ] ≡ B <[ (pi1 i j A B t) .. ] : Sort j).
    { intros u hu. apply hB1. assumption. }
    assert (hp1t : Γ ⊢< i > pi1 i j A B t : A) by (econstructor ; eassumption).
    assert (hp1t' : Γ ⊢< i > pi1 i j A B t' : A) by (econstructor ; eassumption).
    assert (hp2t : Γ ⊢< j > pi2 i j A B t : B <[ (pi1 i j A B t) .. ]) by (econstructor ; eassumption).
    assert (hp2t' : Γ ⊢< j > pi2 i j A B t' : B <[ (pi1 i j A B t) .. ]).
    { eapply type_conv. 1: (econstructor ; eassumption). apply hB2. assumption. }
    assert (htt : Γ ⊢< lmax i j > t ≡ t : Sigma i j A B) by (apply conv_refl ; assumption).
    destruct (whnf_sigma_cases _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hw0S)
      (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) (proj2 hw0))
      as [(i1 & j1 & A1 & B1 & m1 & m2 & e) | hs0].
    all: destruct (whnf_sigma_cases _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hw0'S)
      (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) (proj2 hw0'))
      as [(i1' & j1' & A1' & B1' & m1' & m2' & e') | hs0'].
    + destruct (hpair _ _ _ _ _ _ _ _ _ hw0 ht0S htt e) as (-> & -> & hm1 & hm2).
      destruct (hpair _ _ _ _ _ _ _ _ _ hw0' ht0'S htt'S e') as (-> & -> & hm1' & hm2').
      subst. eapply lz_pair. 1-4: eassumption.
      * eapply ih1. all: eassumption.
      * eapply ih2. 1,2: eassumption. 1: exact hr. 1: (eapply force_cod_sigma ; eassumption).
        1: (apply hty1 ; assumption). all: assumption.
    + destruct (hpair _ _ _ _ _ _ _ _ _ hw0 ht0S htt e) as (-> & -> & hm1 & hm2).
      destruct (hne _ _ _ ht0'S htt'S hw0'S) as (hn1 & hn2).
      subst. eapply lz_pair_ne. 1-5: eassumption.
      * eapply ih1. all: eassumption.
      * eapply ih2. 1,2: eassumption. 1: exact hr. 1: (eapply force_cod_sigma ; eassumption).
        1: (apply hty1 ; assumption). all: assumption.
    + destruct (hpair _ _ _ _ _ _ _ _ _ hw0' ht0'S htt'S e') as (-> & -> & hm1' & hm2').
      destruct (hne _ _ _ ht0S htt hw0S) as (hn1 & hn2).
      subst. eapply lz_ne_pair. 1-5: eassumption.
      * eapply ih1. all: eassumption.
      * eapply ih2. 1,2: eassumption. 1: exact hr. 1: (eapply force_cod_sigma ; eassumption).
        1: (apply hty1 ; assumption). all: assumption.
    + destruct (hne _ _ _ ht0S htt hw0S) as (hn1 & hn2).
      destruct (hne _ _ _ ht0'S htt'S hw0'S) as (hn1' & hn2').
      eapply lz_ne_sigma. 1-6: eassumption.
      * eapply ih1. 1,2: eassumption. 1: exact hr. 1: constructor. all: eassumption.
      * eapply ih2. 1,2: eassumption. 1: exact hr. 1: constructor. 2,3: eassumption.
        apply hty1. apply conv_trans with (u := t0). 2: exact ht0S. apply conv_sym. exact hw0S.
  - (* unit *)
    intros Γ T k t t' hon hT l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (tf_unit Γ T k t t' hon hT) as htf.
    pose proof (tf_sound _ _ _ _ _ ht ht' htf) as htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTU.
    pose proof (whnf_unit _ _ _ _ (conv_trans _ _ _ _ _ _ hT0 hTU)) as hT0w.
    destruct (whn_conv_tf _ _ _ _ _ _ htf ht ht0) as (w0 & hw0).
    destruct (whn_conv_tf _ _ _ _ _ t0' htf ht) as (w0' & hw0').
    { eapply conv_trans. 1: exact ht0'. apply conv_sym. exact htt'. }
    assert (hw0T : Γ ⊢< l > w0 : T) by (eapply red_w_typing ; [ eapply validity_conv_left ; exact ht0 | exact hw0 ]).
    assert (hw0'T : Γ ⊢< l > w0' : T) by (eapply red_w_typing ; [ eapply validity_conv_left ; exact ht0' | exact hw0' ]).
    destruct (whnf_unit_cases _ _ _ _ _ hw0T hTU (proj2 hw0)) as [(k1 & ->) | hs0].
    all: destruct (whnf_unit_cases _ _ _ _ _ hw0'T hTU (proj2 hw0')) as [(k1' & ->) | hs0'].
    + eapply lz_star. all: eassumption.
    + eapply lz_star_ne. all: eassumption.
    + eapply lz_ne_star. all: eassumption.
    + eapply lz_ne_unit. all: eassumption.
  - (* zero *)
    intros Γ T t t' hT hw hw' l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTN.
    assert (htN : Γ ⊢< l > t : Nat) by (eapply type_conv ; eassumption).
    pose proof (lvl_nat _ _ _ htN). subst.
    apply lz_zero.
    + eapply zero_whnf. eapply conv_conv. 2: exact hTN.
      eapply conv_trans. 1: exact ht0. eapply red_w_nf_conv. all: eassumption.
    + eapply zero_whnf. eapply conv_conv. 2: exact hTN.
      eapply conv_trans. 1: exact ht0'. eapply red_w_nf_conv. all: eassumption.
  - (* successor *)
    intros Γ T t t' m m' hT hw hw' h ih l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTN.
    assert (htN : Γ ⊢< l > t : Nat) by (eapply type_conv ; eassumption).
    pose proof (lvl_nat _ _ _ htN). subst.
    assert (htm : Γ ⊢< lzero > t0 ≡ succ m : Nat).
    { eapply conv_conv. 2: exact hTN. eapply conv_trans. 1: exact ht0. eapply red_w_nf_conv. all: eassumption. }
    assert (htm' : Γ ⊢< lzero > t0' ≡ succ m' : Nat).
    { eapply conv_conv. 2: exact hTN. eapply conv_trans. 1: exact ht0'. eapply red_w_nf_conv. all: eassumption. }
    destruct (succ_whnf _ _ _ htm) as (m0 & hw0 & hm0).
    destruct (succ_whnf _ _ _ htm') as (m0' & hw0' & hm0').
    eapply lz_succ. 1,2: eassumption.
    eapply ih. 3: exact hr. 3: constructor. 4,5: eassumption.
    + pose proof (validity_conv_right _ _ _ _ _ htm) as hs. apply type_inv in hs. inversion hs. assumption.
    + pose proof (validity_conv_right _ _ _ _ _ htm') as hs. apply type_inv in hs. inversion hs. assumption.
    + apply conv_refl. constructor. eapply validity_ty_ctx. exact htN.
  - (* universe *)
    intros Γ T k t t' k' hT hw hw' l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< l > t : Sort k) by (eapply type_conv ; eassumption).
    pose proof (lvl_sort _ _ _ _ htS). subst.
    apply lz_sort with (k := k').
    + eapply whnf_sort. eapply conv_conv. 2: exact hTS.
      eapply conv_trans. 1: exact ht0. eapply red_w_nf_conv. all: eassumption.
    + eapply whnf_sort. eapply conv_conv. 2: exact hTS.
      eapply conv_trans. 1: exact ht0'. eapply red_w_nf_conv. all: eassumption.
  - (* unit type *)
    intros Γ T k t t' k' hon hT hw hw' l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< l > t : Sort k) by (eapply type_conv ; eassumption).
    pose proof (lvl_sort _ _ _ _ htS). subst.
    apply lz_unit_ty with (k := k'). 1: assumption.
    + eapply whnf_unit. eapply conv_conv. 2: exact hTS.
      eapply conv_trans. 1: exact ht0. eapply red_w_nf_conv. all: eassumption.
    + eapply whnf_unit. eapply conv_conv. 2: exact hTS.
      eapply conv_trans. 1: exact ht0'. eapply red_w_nf_conv. all: eassumption.
  - (* natural numbers *)
    intros Γ T k t t' hT hw hw' l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< l > t : Sort k) by (eapply type_conv ; eassumption).
    pose proof (lvl_sort _ _ _ _ htS). subst.
    apply lz_nat.
    + eapply whnf_nat. eapply conv_conv. 2: exact hTS.
      eapply conv_trans. 1: exact ht0. eapply red_w_nf_conv. all: eassumption.
    + eapply whnf_nat. eapply conv_conv. 2: exact hTS.
      eapply conv_trans. 1: exact ht0'. eapply red_w_nf_conv. all: eassumption.
  - (* Π type *)
    intros Γ T k t t' i j A B A' B' hT hw hw' hA ihA hB ihB l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< l > t : Sort k) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< l > t' : Sort k) by (eapply type_conv ; eassumption).
    pose proof (lvl_sort _ _ _ _ htS). subst.
    pose proof (red_w_nf_conv _ _ _ _ _ htS hw) as htP.
    pose proof (red_w_nf_conv _ _ _ _ _ htS' hw') as htP'.
    pose proof (validity_conv_right _ _ _ _ _ htP) as hP. apply type_inv in hP. inversion hP. subst. clear hP.
    pose proof (validity_conv_right _ _ _ _ _ htP') as hP'. apply type_inv in hP'. inversion hP'. subst. clear hP'.
    destruct (whnf_pi _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht0 hTS) htP))
      as (A0 & B0 & hw0 & hA0 & hB0).
    destruct (whnf_pi _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht0' hTS) htP'))
      as (A0' & B0' & hw0' & hA0' & hB0').
    pose proof (tf_sound _ _ _ _ _ A_Wt A_Wt0 hA) as hAA.
    eapply lz_pi_ty. 1,2: eassumption.
    + eapply ihA. all: try eassumption. 1: constructor. apply conv_refl. constructor.
      eapply validity_ty_ctx. eassumption.
    + eapply ihB. 1: eassumption.
      * eapply ty_conv_ext. 1: eassumption. apply conv_sym. assumption.
      * econstructor. 1: exact hr. 1: constructor. exact hA0.
      * constructor.
      * apply conv_refl. constructor. eapply validity_ty_ctx. eassumption.
      * eapply conv_conv_ext. all: eassumption.
      * eapply conv_conv_ext. 1: eassumption. eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
  - (* Σ type *)
    intros Γ T k t t' i j A B A' B' hT hw hw' hA ihA hB ihB l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< l > t : Sort k) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< l > t' : Sort k) by (eapply type_conv ; eassumption).
    pose proof (lvl_sort _ _ _ _ htS). subst.
    pose proof (red_w_nf_conv _ _ _ _ _ htS hw) as htP.
    pose proof (red_w_nf_conv _ _ _ _ _ htS' hw') as htP'.
    pose proof (validity_conv_right _ _ _ _ _ htP) as hP. apply type_inv in hP. inversion hP. subst. clear hP.
    pose proof (validity_conv_right _ _ _ _ _ htP') as hP'. apply type_inv in hP'. inversion hP'. subst. clear hP'.
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht0 hTS) htP))
      as (A0 & B0 & hw0 & hA0 & hB0).
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht0' hTS) htP'))
      as (A0' & B0' & hw0' & hA0' & hB0').
    pose proof (tf_sound _ _ _ _ _ A_Wt A_Wt0 hA) as hAA.
    eapply lz_sigma_ty. 1,2: eassumption.
    + eapply ihA. all: try eassumption. 1: constructor. apply conv_refl. constructor.
      eapply validity_ty_ctx. eassumption.
    + eapply ihB. 1: eassumption.
      * eapply ty_conv_ext. 1: eassumption. apply conv_sym. assumption.
      * econstructor. 1: exact hr. 1: constructor. exact hA0.
      * constructor.
      * apply conv_refl. constructor. eapply validity_ty_ctx. eassumption.
      * eapply conv_conv_ext. all: eassumption.
      * eapply conv_conv_ext. 1: eassumption. eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
  - (* neutral *)
    intros Γ T C t t' s s' U hT hC hw hw' h ih l Ξ L T0 t0 t0' ht ht' hr hL hT0 ht0 ht0'.
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTC.
    assert (htC : Γ ⊢< l > t : C) by (eapply type_conv ; eassumption).
    assert (htC' : Γ ⊢< l > t' : C) by (eapply type_conv ; eassumption).
    pose proof (red_w_nf_conv _ _ _ _ _ htC hw) as hts.
    pose proof (red_w_nf_conv _ _ _ _ _ htC' hw') as hts'.
    destruct (tf_ne_whne _ _ _ _ h) as (hs & hs').
    assert (hnn : ∀ h, ¬ neg Γ C h).
    { eapply pos_or_whne_nonneg. 2: eassumption. apply conv_refl. eapply validity_conv_right. eassumption. }
    destruct (key_lemma Γ l C t0 s hnn (proj2 hw)) as (s0 & hw0 & hc0).
    { eapply conv_trans. 2: exact hts. eapply conv_conv. all: eassumption. }
    destruct (key_lemma Γ l C t0' s' hnn (proj2 hw')) as (s0' & hw0' & hc0').
    { eapply conv_trans. 2: exact hts'. eapply conv_conv. all: eassumption. }
    pose proof (proj2 (head_cmp_whne _ _ _ hc0) hs) as hs0.
    pose proof (proj2 (head_cmp_whne _ _ _ hc0') hs') as hs0'.
    destruct (neutral_type_whnf _ _ _ _ (conv_trans _ _ _ _ _ _ hT0 hTC) hC) as (C0 & hT0w & hC0).
    destruct (ih l C l C Ξ s0 s0') as (LU & U0 & hn & _).
    1,2: eapply validity_conv_right ; eassumption.
    1: exact hr.
    1,2: apply head_cmp_whne_cmp ; assumption.
    eapply lz_whne. all: eassumption.
  - (* variable *)
    intros Γ x k A hx l T l' T' Ξ S0 S0' hS hS' hr h0 h0'.
    inversion h0. inversion h0'. subst.
    destruct (lrel_var_complete _ _ _ _ _ hr hx) as (L & A0 & hlv & hL & hA0).
    pose proof hS as hS1. apply type_inv in hS1. inversion hS1. subst.
    destruct (var_unique _ _ _ _ _ _ hx var_in_ctx) as [-> ->].
    exists L, A0. split. 2: split. 2,3: assumption.
    constructor. assumption.
  - (* application *)
    intros Γ i j A B i' j' A' B' i'' j'' A'' B'' m m' q q' U hm ihm hU hq ihq l T l' T' Ξ S0 S0' hS hS' hr h0 h0'.
    inversion h0 as [| ? ? A2 B2 m0 q0 ? ? ? ? cA cB cm cq | | | ]. subst.
    inversion h0' as [| ? ? A2' B2' m0' q0' ? ? ? ? cA' cB' cm' cq' | | | ]. subst.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (proj2 tf_sound_gen _ _ _ _ hm _ _ _ _ t_Wt t_Wt0) as (hUP & hmm').
    pose proof (red_w_nf_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ hUP) hU) as hUw.
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_sym _ _ _ _ _ hUw) hUP))
      as (<- & <- & hAA & hBB).
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    destruct (ihm _ _ _ _ _ _ _ t_Wt t_Wt0 hr cm cm') as (LU & U0 & hn & hLU & hU0).
    destruct (whnf_pi _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ hU0 hUw)) as (A0 & B0 & hU0w & hA0 & hB0).
    assert (hAA'' : Γ ⊢< lsucc i > A'' ≡ A : Sort i).
    { eapply conv_trans. 1: (apply conv_sym ; exact hAA'). apply conv_sym. exact hAA. }
    assert (hqq : Γ ⊢< i > q0 ≡ q : A).
    { eapply conv_conv. 1: exact cq. eapply conv_trans. 1: exact cA. apply conv_sym. exact hAA. }
    exists (Lcod LU q0), (B0 <[ q0 .. ]). split. 2: split.
    + constructor. 1: assumption.
      eapply ihq. 1: (eapply type_conv ; [ eassumption | apply conv_sym ; exact hAA ]).
      1: (eapply type_conv ; [ eassumption | exact hAA'' ]).
      1: exact hr. 1: (eapply force_dom_pi ; eassumption). 1: exact hA0. 1: exact hqq.
      eapply conv_conv. 1: exact cq'. eapply conv_trans. 1: exact cA'. exact hAA''.
    + eapply force_cod_pi. all: eassumption.
    + eapply conv_subst1. 1: exact hB0.
      eapply conv_conv. 1: exact hqq. apply conv_sym. exact hA0.
  - (* first projection *)
    intros Γ i j A B i' j' A' B' i'' j'' A'' B'' m m' U hm ihm hU l T l' T' Ξ S0 S0' hS hS' hr h0 h0'.
    inversion h0 as [| | ? ? A2 B2 m0 ? ? ? cA cB cm | | ]. subst.
    inversion h0' as [| | ? ? A2' B2' m0' ? ? ? cA' cB' cm' | | ]. subst.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (proj2 tf_sound_gen _ _ _ _ hm _ _ _ _ t_Wt t_Wt0) as (hUP & hmm').
    pose proof (red_w_nf_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ hUP) hU) as hUw.
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_sym _ _ _ _ _ hUw) hUP))
      as (<- & <- & hAA & hBB).
    destruct (ihm _ _ _ _ _ _ _ t_Wt t_Wt0 hr cm cm') as (LU & U0 & hn & hLU & hU0).
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ hU0 hUw)) as (A0 & B0 & hU0w & hA0 & hB0).
    exists (Ldom LU), A0. split. 2: split.
    + constructor. assumption.
    + eapply force_dom_sigma. all: eassumption.
    + assumption.
  - (* second projection *)
    intros Γ i j A B i' j' A' B' i'' j'' A'' B'' m m' U hm ihm hU l T l' T' Ξ S0 S0' hS hS' hr h0 h0'.
    inversion h0 as [| | | ? ? A2 B2 m0 ? ? ? cA cB cm | ]. subst.
    inversion h0' as [| | | ? ? A2' B2' m0' ? ? ? cA' cB' cm' | ]. subst.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (proj2 tf_sound_gen _ _ _ _ hm _ _ _ _ t_Wt t_Wt0) as (hUP & hmm').
    pose proof (red_w_nf_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ hUP) hU) as hUw.
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_sym _ _ _ _ _ hUw) hUP))
      as (<- & <- & hAA & hBB).
    destruct (ihm _ _ _ _ _ _ _ t_Wt t_Wt0 hr cm cm') as (LU & U0 & hn & hLU & hU0).
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ hU0 hUw)) as (A0 & B0 & hU0w & hA0 & hB0).
    assert (hmS : Γ ⊢< lmax i j > m : Sigma i j A B).
    { eapply type_conv. 1: exact t_Wt. apply conv_sym. apply conv_sigma'. all: assumption. }
    pose proof (whne_cmp_sound _ _ _ _ _ (whne_cmp_typing _ _ _ _ _ hmS cm) cm) as hm0m.
    exists (Lcod LU (pi1 i j A0 B0 m0)), (B0 <[ (pi1 i j A0 B0 m0) .. ]). split. 2: split.
    + eapply lz_pi2. 1: assumption.
      * eapply force_dom_sigma. all: eassumption.
      * eapply force_cod_var_sigma. all: eassumption.
    + eapply force_cod_sigma. all: eassumption.
    + eapply conv_subst1. 1: exact hB0.
      eapply conv_conv. 2: (apply conv_sym ; exact hA0).
      apply conv_sym. apply pi1_conv.
      * apply conv_sym. assumption.
      * apply conv_sym. eapply conv_conv_ext. all: eassumption.
      * apply conv_sym. assumption.
  - (* recursor *)
    intros Γ k P P' m m' a a' b b' U hm ihm hU hP ihP ha iha hb ihb l T l' T' Ξ S0 S0' hS hS' hr h0 h0'.
    inversion h0 as [| | | | ? P0 m0 a0 b0 ? ? ? ? cP cm ca cb]. subst.
    inversion h0' as [| | | | ? P0' m0' a0' b0' ? ? ? ? cP' cm' ca' cb']. subst.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eassumption).
    assert (hrN : lrel (LT Nat :: Ξ) (Γ ,, (lzero , Nat))).
    { econstructor. 1: exact hr. 1: constructor. apply conv_refl. constructor. assumption. }
    pose proof (tf_sound _ _ _ _ _ P_Wt P_Wt0 hP) as hPP.
    destruct (ihm _ _ _ _ _ _ _ t_Wt t_Wt0 hr cm cm') as (LU & U0 & hn & _).
    pose proof (whne_cmp_sound _ _ _ _ _ (whne_cmp_typing _ _ _ _ _ t_Wt cm) cm) as hm0m.
    assert (hP0' : Γ ,, (lzero , Nat) ⊢< lsucc k > P0' ≡ P : Sort k).
    { eapply conv_trans. 1: exact cP'. apply conv_sym. exact hPP. }
    exists (LT (P0 <[ m0 .. ])), (P0 <[ m0 .. ]). split. 2: split.
    + eapply lz_rec. 1: exact hn.
      * eapply ihP. 1,2: eassumption. 1: exact hrN. 1: constructor.
        -- apply conv_refl. eapply validity_ty_ty. exact P_Wt.
        -- exact cP.
        -- exact cP'.
      * eapply iha. 1: eassumption.
        -- eapply type_conv. 1: eassumption.
           eapply conv_subst1. 1: (apply conv_sym ; exact hPP). apply conv_refl. constructor. assumption.
        -- exact hr.
        -- constructor.
        -- eapply conv_subst1. 1: exact cP. apply conv_refl. constructor. assumption.
        -- eapply conv_conv. 1: exact ca.
           eapply conv_subst1. 1: exact cP. apply conv_refl. constructor. assumption.
        -- eapply conv_conv. 1: exact ca'.
           eapply conv_subst1. 1: exact hP0'. apply conv_refl. constructor. assumption.
      * eapply ihb. 1: eassumption.
        -- eapply ty_conv_ext. 2: (apply conv_sym ; exact hPP).
           eapply type_conv. 1: eassumption. apply conv_psucc. apply conv_sym. exact hPP.
        -- econstructor. 1: exact hrN. 1: constructor. exact cP.
        -- constructor.
        -- eapply conv_conv_ext. 2: exact cP. apply conv_psucc. exact cP.
        -- eapply conv_conv_ext. 2: exact cP.
           eapply conv_conv. 1: exact cb. apply conv_psucc. exact cP.
        -- eapply conv_conv_ext. 2: exact hP0'.
           eapply conv_conv. 1: exact cb'. apply conv_psucc. exact hP0'.
    + constructor.
    + eapply conv_subst1. 1: exact cP. exact hm0m.
Qed.

(** Completeness of the term-first checker (Section 8.2), assuming that every
  reduction-free normalisable term is weak head normalising. *)
Theorem lz_complete Γ l t t' T :
  rfn Γ l t T →
  Γ ⊢< l > t ≡ t' : T →
  lctx_of Γ ⊩ t ≈ t' : LT T.
Proof.
  intros hrfn h.
  pose proof (tf_complete _ _ _ _ _ hrfn h) as htf.
  eapply (proj1 lz_of_tf). 1: exact htf.
  - eapply validity_conv_left. exact h.
  - eapply validity_conv_right. exact h.
  - apply lrel_of. eapply validity_conv_ctx. exact h.
  - constructor.
  - apply conv_refl. eapply validity_ty_ty. eapply validity_conv_left. exact h.
  - apply conv_refl. eapply validity_conv_left. exact h.
  - apply conv_refl. eapply validity_conv_right. exact h.
Qed.

End Completeness.

(** Without unit types, the term-first checker is complete on reduction-free normalisable
  terms (Section 8.2), by Theorem 8.3. *)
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
