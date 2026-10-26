(** * Typing and conversion (Section 2.2, Definition 2.2)

  The type system of the report, following the presentation of the typed-confluence
  project: judgements are indexed by the level of the type, and conversion is typed.
  Levels are natural numbers, and [S l] is the level [l⁺] of the report. *)

From Stdlib Require Import Utf8 List Arith.
From DTT Require Import core unscoped Ast SubstNotations RAsimpl Ast_rasimpl BasicAST.

Import ListNotations.
Import CombineNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

Reserved Notation "Γ ∋< l > x : T" (at level 50, l, x, T at next level).
Reserved Notation "Γ ⊢< l > t : T" (at level 50, l, t, T at next level).
Reserved Notation "Γ ⊢< l > t ≡ u : T" (at level 50, l, t, u, T at next level).
Reserved Notation "⊢ Γ" (at level 50).

(** Contexts are lists of declarations [(l, A)], the most recent one first. *)
Definition ctx := list (level * term).

Notation "'∙'" :=
  (@nil (level * term)).

Notation "Γ ,, d" :=
  (@cons (level * term) d Γ) (at level 20, d at next level).

Notation "Γ ,,, Δ" :=
  (@List.app (level * term) Δ Γ) (at level 25, Δ at next level, left associativity).

(** The variable [x] has type [T] at level [l] in [Γ]. *)
Inductive varty : ctx → nat → level → term → Prop :=
| vartyO Γ l A : Γ ,, (l , A) ∋< l > 0 : S ⋅ A
| vartyS Γ i j A B x : Γ ∋< i > x : A → Γ ,, (j, B) ∋< i > S x : S ⋅ A
where "Γ ∋< l > x : T" := (varty Γ x l T).

(** The successor substitution [x ↦ succ x, y ↦ y], used for the step case of
  the recursor: [P <[ psucc ]] is [P[suc x/z]] in the context [Γ, x : Nat, y : P[x/z]]. *)
Definition psucc := succ (var 1) .: (shift >> (shift >> var)).

Inductive typing : ctx → level → term → term → Prop :=

(** Figure 1 *)

| type_var :
    ∀ Γ x l A,
      ⊢ Γ →
      Γ ∋< l > x : A →
      Γ ⊢< l > var x : A

| type_sort :
    ∀ Γ l,
      ⊢ Γ →
      Γ ⊢< S (S l) > Sort l : Sort (S l)

| type_pi :
    ∀ Γ i j A B,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ⊢< S (max i j) > Pi i j A B : Sort (max i j)

| type_lam :
    ∀ Γ i j A B t,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ,, (i , A) ⊢< j > t : B →
      Γ ⊢< max i j > lam i j A B t : Pi i j A B

| type_app :
    ∀ Γ i j A B t u,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ⊢< max i j > t : Pi i j A B →
      Γ ⊢< i > u : A →
      Γ ⊢< j > app i j A B t u : B <[ u .. ]

| type_sigma :
    ∀ Γ i j A B,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ⊢< S (max i j) > Sigma i j A B : Sort (max i j)

| type_pair :
    ∀ Γ i j A B a b,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ⊢< i > a : A →
      Γ ⊢< j > b : B <[ a .. ] →
      Γ ⊢< max i j > pair i j A B a b : Sigma i j A B

| type_pi1 :
    ∀ Γ i j A B t,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ⊢< max i j > t : Sigma i j A B →
      Γ ⊢< i > pi1 i j A B t : A

| type_pi2 :
    ∀ Γ i j A B t,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ⊢< max i j > t : Sigma i j A B →
      Γ ⊢< j > pi2 i j A B t : B <[ (pi1 i j A B t) .. ]

| type_unit :
    ∀ Γ l,
      ⊢ Γ →
      Γ ⊢< S l > Unit l : Sort l

| type_star :
    ∀ Γ l,
      ⊢ Γ →
      Γ ⊢< l > star l : Unit l

| type_nat :
    ∀ Γ,
      ⊢ Γ →
      Γ ⊢< 1 > Nat : Sort 0

| type_zero :
    ∀ Γ,
      ⊢ Γ →
      Γ ⊢< 0 > zero : Nat

| type_succ :
    ∀ Γ t,
      Γ ⊢< 0 > t : Nat →
      Γ ⊢< 0 > succ t : Nat

| type_rec :
    ∀ Γ l P t a b,
      Γ ,, (0 , Nat) ⊢< S l > P : Sort l →
      Γ ⊢< 0 > t : Nat →
      Γ ⊢< l > a : P <[ zero .. ] →
      Γ ,, (0 , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
      Γ ⊢< l > rec l P t a b : P <[ t .. ]

| type_conv :
    ∀ Γ l A B t,
      Γ ⊢< l > t : A →
      Γ ⊢< S l > A ≡ B : Sort l →
      Γ ⊢< l > t : B

with conversion : ctx → level → term → term → term → Prop :=

(** Figure 2: congruence rules *)

| conv_pi :
    ∀ Γ i j A B A' B',
      Γ ⊢< S i > A : Sort i →
      Γ ⊢< S i > A ≡ A' : Sort i →
      Γ ,, (i , A) ⊢< S j > B ≡ B' : Sort j →
      Γ ⊢< S (max i j) > Pi i j A B ≡ Pi i j A' B' : Sort (max i j)

| conv_lam :
    ∀ Γ i j A B t A' B' t',
      Γ ⊢< S i > A : Sort i →
      Γ ⊢< S i > A ≡ A' : Sort i →
      Γ ,, (i , A) ⊢< S j > B ≡ B' : Sort j →
      Γ ,, (i , A) ⊢< j > t ≡ t' : B →
      Γ ⊢< max i j > lam i j A B t ≡ lam i j A' B' t' : Pi i j A B

| conv_app :
    ∀ Γ i j A B t u A' B' t' u',
      Γ ⊢< S i > A : Sort i →
      Γ ⊢< S i > A ≡ A' : Sort i →
      Γ ,, (i , A) ⊢< S j > B ≡ B' : Sort j →
      Γ ⊢< max i j > t ≡ t' : Pi i j A B →
      Γ ⊢< i > u ≡ u' : A →
      Γ ⊢< j > app i j A B t u ≡ app i j A' B' t' u' : B <[ u .. ]

| conv_sigma :
    ∀ Γ i j A B A' B',
      Γ ⊢< S i > A : Sort i →
      Γ ⊢< S i > A ≡ A' : Sort i →
      Γ ,, (i , A) ⊢< S j > B ≡ B' : Sort j →
      Γ ⊢< S (max i j) > Sigma i j A B ≡ Sigma i j A' B' : Sort (max i j)

| conv_pair :
    ∀ Γ i j A B a b A' B' a' b',
      Γ ⊢< S i > A : Sort i →
      Γ ⊢< S i > A ≡ A' : Sort i →
      Γ ,, (i , A) ⊢< S j > B ≡ B' : Sort j →
      Γ ⊢< i > a ≡ a' : A →
      Γ ⊢< j > b ≡ b' : B <[ a .. ] →
      Γ ⊢< max i j > pair i j A B a b ≡ pair i j A' B' a' b' : Sigma i j A B

| conv_pi1 :
    ∀ Γ i j A B t A' B' t',
      Γ ⊢< S i > A : Sort i →
      Γ ⊢< S i > A ≡ A' : Sort i →
      Γ ,, (i , A) ⊢< S j > B ≡ B' : Sort j →
      Γ ⊢< max i j > t ≡ t' : Sigma i j A B →
      Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A' B' t' : A

| conv_pi2 :
    ∀ Γ i j A B t A' B' t',
      Γ ⊢< S i > A : Sort i →
      Γ ⊢< S i > A ≡ A' : Sort i →
      Γ ,, (i , A) ⊢< S j > B ≡ B' : Sort j →
      Γ ⊢< max i j > t ≡ t' : Sigma i j A B →
      Γ ⊢< j > pi2 i j A B t ≡ pi2 i j A' B' t' : B <[ (pi1 i j A B t) .. ]

| conv_succ :
    ∀ Γ t t',
      Γ ⊢< 0 > t ≡ t' : Nat →
      Γ ⊢< 0 > succ t ≡ succ t' : Nat

| conv_rec :
    ∀ Γ l P t a b P' t' a' b',
      Γ ,, (0 , Nat) ⊢< S l > P : Sort l →
      Γ ,, (0 , Nat) ⊢< S l > P ≡ P' : Sort l →
      Γ ⊢< 0 > t ≡ t' : Nat →
      Γ ⊢< l > a ≡ a' : P <[ zero .. ] →
      Γ ,, (0 , Nat) ,, (l , P) ⊢< l > b ≡ b' : P <[ psucc ] →
      Γ ⊢< l > rec l P t a b ≡ rec l P' t' a' b' : P <[ t .. ]

(** Figure 3: computation rules *)

| conv_beta :
    ∀ Γ i j A B t u,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ,, (i , A) ⊢< j > t : B →
      Γ ⊢< i > u : A →
      Γ ⊢< j > app i j A B (lam i j A B t) u ≡ t <[ u .. ] : B <[ u .. ]

| conv_pi1pair :
    ∀ Γ i j A B a b,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ⊢< i > a : A →
      Γ ⊢< j > b : B <[ a .. ] →
      Γ ⊢< i > pi1 i j A B (pair i j A B a b) ≡ a : A

| conv_pi2pair :
    ∀ Γ i j A B a b,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ⊢< i > a : A →
      Γ ⊢< j > b : B <[ a .. ] →
      Γ ⊢< j > pi2 i j A B (pair i j A B a b) ≡ b : B <[ a .. ]

| conv_rec_zero :
    ∀ Γ l P a b,
      Γ ,, (0 , Nat) ⊢< S l > P : Sort l →
      Γ ⊢< l > a : P <[ zero .. ] →
      Γ ,, (0 , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
      Γ ⊢< l > rec l P zero a b ≡ a : P <[ zero .. ]

| conv_rec_succ :
    ∀ Γ l P t a b,
      Γ ,, (0 , Nat) ⊢< S l > P : Sort l →
      Γ ⊢< 0 > t : Nat →
      Γ ⊢< l > a : P <[ zero .. ] →
      Γ ,, (0 , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
      Γ ⊢< l > rec l P (succ t) a b ≡ b <[ (rec l P t a b) .: t .. ] : P <[ (succ t) .. ]

(** Figure 3: extensionality rules *)

| conv_eta_pi :
    ∀ Γ i j A B t,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ⊢< max i j > t : Pi i j A B →
      Γ ⊢< max i j > t ≡ lam i j A B (app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0)) : Pi i j A B

| conv_eta_sigma :
    ∀ Γ i j A B t,
      Γ ⊢< S i > A : Sort i →
      Γ ,, (i , A) ⊢< S j > B : Sort j →
      Γ ⊢< max i j > t : Sigma i j A B →
      Γ ⊢< max i j > t ≡ pair i j A B (pi1 i j A B t) (pi2 i j A B t) : Sigma i j A B

| conv_eta_unit :
    ∀ Γ l t,
      Γ ⊢< l > t : Unit l →
      Γ ⊢< l > t ≡ star l : Unit l

(** Figure 2: equivalence and conversion of types. They come last, so that [econstructor]
    tries the other rules first. *)

| conv_refl :
    ∀ Γ l t A,
      Γ ⊢< l > t : A →
      Γ ⊢< l > t ≡ t : A

| conv_sym :
    ∀ Γ l t u A,
      Γ ⊢< l > t ≡ u : A →
      Γ ⊢< l > u ≡ t : A

| conv_trans :
    ∀ Γ l t u v A,
      Γ ⊢< l > t ≡ u : A →
      Γ ⊢< l > u ≡ v : A →
      Γ ⊢< l > t ≡ v : A

| conv_conv :
    ∀ Γ l A B t t',
      Γ ⊢< l > t ≡ t' : A →
      Γ ⊢< S l > A ≡ B : Sort l →
      Γ ⊢< l > t ≡ t' : B

with ctx_typing : ctx → Prop :=

| ctx_nil :
    ⊢ ∙

| ctx_cons :
    ∀ Γ l A,
      ⊢ Γ →
      Γ ⊢< S l > A : Sort l →
      ⊢ Γ ,, (l , A)

where "Γ ⊢< l > t : A" := (typing Γ l t A)
and   "Γ ⊢< l > t ≡ u : A" := (conversion Γ l t u A)
and   "⊢ Γ" := (ctx_typing Γ).

(** Well-typed renamings, substitutions and convertible substitutions, and convertible
  contexts. The judgements [Δ ⊢s σ : Γ] and [Δ ⊢s σ ≡ τ : Γ] are the ones of Section 2.3,
  without the well-formedness of [Δ], which is assumed separately when needed. *)

Reserved Notation "Γ ⊢r ρ : Δ" (at level 50, ρ, Δ at next level).

Inductive WellRen (Γ : ctx) (ρ : nat → nat) : ctx → Prop :=
| well_rempty : Γ ⊢r ρ : ∙
| well_rcons Δ l A :
  Γ ⊢r (↑ >> ρ) : Δ →
  Γ ∋< l > ρ 0 : (S >> ρ) ⋅ A →
  Γ ⊢r ρ : Δ ,, (l , A)
where "Γ ⊢r ρ : Δ" := (WellRen Γ ρ Δ).

Reserved Notation "Γ ⊢s σ : Δ" (at level 50, σ, Δ at next level).
Reserved Notation "Γ ⊢s σ ≡ τ : Δ" (at level 50, σ, τ, Δ at next level).

Inductive WellSubst (Γ : ctx) : ctx → (nat → term) → Prop :=
| well_sempty (σ : nat → term) :
  Γ ⊢s σ : ∙
| well_scons (σ : nat → term) (Δ : ctx) l (A : term) :
  Γ ⊢s (↑ >> σ) : Δ →
  Γ ⊢< l > σ 0 : A <[ ↑ >> σ ] →
  Γ ⊢s σ : (Δ ,, (l , A))
where "Γ ⊢s σ : Δ" := (WellSubst Γ Δ σ).

Inductive ConvSubst (Γ : ctx) : ctx → (nat → term) → (nat → term) → Prop :=
| conv_sempty (σ τ : nat → term) : Γ ⊢s σ ≡ τ : ∙
| conv_scons (σ τ : nat → term) (Δ : ctx) l A :
  Γ ⊢s (↑ >> σ) ≡ (↑ >> τ) : Δ →
  Γ ⊢< l > σ var_zero ≡ τ var_zero : A <[ ↑ >> σ ] →
  Γ ⊢s σ ≡ τ : Δ ,, (l , A)
where "Γ ⊢s σ ≡ τ : Δ" := (ConvSubst Γ Δ σ τ).

Reserved Notation "⊢ Γ ≡ Δ" (at level 50, Δ at next level).

Inductive ConvCtx : ctx → ctx → Prop :=
| conv_cempty : ⊢ ∙ ≡ ∙
| conv_ccons Γ A Δ B l :
  ⊢ Γ ≡ Δ →
  Γ ⊢< S l > A ≡ B : Sort l →
  ⊢ (Γ ,, (l , A)) ≡ (Δ ,, (l , B))
where "⊢ Γ ≡ Δ" := (ConvCtx Γ Δ).
