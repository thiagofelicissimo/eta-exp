From Stdlib Require Import Utf8 List Relation_Operators.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl Typing.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

Reserved Notation "t →β u" (at level 70).
Reserved Notation "Γ ⊢ t →η u : A"
  (at level 70, t at level 60, u at level 60, A at level 60).
Reserved Notation "Γ ⊢ t →βη u : A"
  (at level 70, t at level 60, u at level 60, A at level 60).

(** * β-reduction

  β-reduction does not depend on types, so it is defined on raw terms.
  Subject reduction ([typing_red_beta] below) shows that it restricts to a
  relation on terms of a given type. *)

Inductive red_beta : term → term → Prop :=

(** Root rules *)

| beta_app_lam A t u :
    app (lam A t) u →β t <[ u .. ]

| beta_pi1_pair t u :
    pi1 (pair t u) →β t

| beta_pi2_pair t u :
    pi2 (pair t u) →β u

| beta_rec_zero A a b :
    rec A zero a b →β a

| beta_rec_succ A n a b :
    rec A (succ n) a b →β b <[ scons (rec A n a b) (n ..) ]

(** Congruence rules *)

| beta_lam A t t' :
    t →β t' →
    lam A t →β lam A t'

| beta_app_l t t' u :
    t →β t' →
    app t u →β app t' u

| beta_app_r t u u' :
    u →β u' →
    app t u →β app t u'

| beta_pair_l t t' u :
    t →β t' →
    pair t u →β pair t' u

| beta_pair_r t u u' :
    u →β u' →
    pair t u →β pair t u'

| beta_pi1 t t' :
    t →β t' →
    pi1 t →β pi1 t'

| beta_pi2 t t' :
    t →β t' →
    pi2 t →β pi2 t'

| beta_succ t t' :
    t →β t' →
    succ t →β succ t'

| beta_rec_n A n n' a b :
    n →β n' →
    rec A n a b →β rec A n' a b

| beta_rec_a A n a a' b :
    a →β a' →
    rec A n a b →β rec A n a' b

| beta_rec_b A n a b b' :
    b →β b' →
    rec A n a b →β rec A n a b'

where "t →β u" := (red_beta t u).

Notation "t →β* u" := (clos_refl_trans term red_beta t u) (at level 70).

(** * η-expansion

  The η-rules are type-directed, so η-expansion is a typed relation
  [Γ ⊢ t →η u : A]. We first define the expansion [η(t)] of a term at a
  negative type. *)

Inductive negative : ty → Prop :=
| negative_arr A B : negative (A ⇒ B)
| negative_prod A B : negative (A ⊗ B)
| negative_unit : negative tUnit.

(** [eta_exp A t] is [η(t)] when [A] is negative, and [t] otherwise.
    In the functional case, [λz. t z] becomes [λ (↑t) 0] in de Bruijn
    notation. *)

Definition eta_exp (A : ty) (t : term) : term :=
  match A with
  | A ⇒ B => lam A (app (S ⋅ t) (var 0))
  | A ⊗ B => pair (pi1 t) (pi2 t)
  | tUnit => star
  | _ => t
  end.

(** As in the paper, η-expansion is unrestricted: the root rule applies
    to every term of negative type, including introductions and the
    principal arguments of eliminations, and in particular we have the
    trivial step [star →η star].

    The congruence rules carry typing premises for the subterms that are not
    reduced, so that [→η] only relates well-typed terms. *)

Inductive red_eta : ctx → term → term → ty → Prop :=

| eta_root Γ A t :
    negative A →
    Γ ⊢ t : A →
    Γ ⊢ t →η eta_exp A t : A

| eta_lam Γ A B t t' :
    Γ ,, A ⊢ t →η t' : B →
    Γ ⊢ lam A t →η lam A t' : A ⇒ B

| eta_app_l Γ A B t t' u :
    Γ ⊢ t →η t' : A ⇒ B →
    Γ ⊢ u : A →
    Γ ⊢ app t u →η app t' u : B

| eta_app_r Γ A B t u u' :
    Γ ⊢ t : A ⇒ B →
    Γ ⊢ u →η u' : A →
    Γ ⊢ app t u →η app t u' : B

| eta_pair_l Γ A B t t' u :
    Γ ⊢ t →η t' : A →
    Γ ⊢ u : B →
    Γ ⊢ pair t u →η pair t' u : A ⊗ B

| eta_pair_r Γ A B t u u' :
    Γ ⊢ t : A →
    Γ ⊢ u →η u' : B →
    Γ ⊢ pair t u →η pair t u' : A ⊗ B

| eta_pi1 Γ A B t t' :
    Γ ⊢ t →η t' : A ⊗ B →
    Γ ⊢ pi1 t →η pi1 t' : A

| eta_pi2 Γ A B t t' :
    Γ ⊢ t →η t' : A ⊗ B →
    Γ ⊢ pi2 t →η pi2 t' : B

| eta_succ Γ t t' :
    Γ ⊢ t →η t' : tNat →
    Γ ⊢ succ t →η succ t' : tNat

| eta_rec_n Γ A n n' a b :
    Γ ⊢ n →η n' : tNat →
    Γ ⊢ a : A →
    Γ ,, tNat ,, A ⊢ b : A →
    Γ ⊢ rec A n a b →η rec A n' a b : A

| eta_rec_a Γ A n a a' b :
    Γ ⊢ n : tNat →
    Γ ⊢ a →η a' : A →
    Γ ,, tNat ,, A ⊢ b : A →
    Γ ⊢ rec A n a b →η rec A n a' b : A

| eta_rec_b Γ A n a b b' :
    Γ ⊢ n : tNat →
    Γ ⊢ a : A →
    Γ ,, tNat ,, A ⊢ b →η b' : A →
    Γ ⊢ rec A n a b →η rec A n a b' : A

where "Γ ⊢ t →η u : A" := (red_eta Γ t u A).

Notation "Γ ⊢ t →η* u : A" :=
  (clos_refl_trans term (λ x y, Γ ⊢ x →η y : A) t u)
  (at level 70, t at level 60, u at level 60, A at level 60).

(** * βη-reduction and conversion

  The union of the two reductions, as a relation on terms of type [A] in
  context [Γ]. *)

Inductive red_beta_eta (Γ : ctx) (A : ty) : term → term → Prop :=
| be_beta t u :
    Γ ⊢ t : A →
    t →β u →
    red_beta_eta Γ A t u
| be_eta t u :
    Γ ⊢ t →η u : A →
    red_beta_eta Γ A t u.

Notation "Γ ⊢ t →βη u : A" := (red_beta_eta Γ A t u).

Notation "Γ ⊢ t →βη* u : A" :=
  (clos_refl_trans term (red_beta_eta Γ A) t u)
  (at level 70, t at level 60, u at level 60, A at level 60).

Notation "Γ ⊢ t =βη u : A" :=
  (clos_refl_sym_trans term (red_beta_eta Γ A) t u)
  (at level 70, t at level 60, u at level 60, A at level 60).

(** * Reduction preserves typing *)

Lemma typing_eta_exp Γ A t :
  negative A →
  Γ ⊢ t : A →
  Γ ⊢ eta_exp A t : A.
Proof.
  intros [] h; cbn.
  - constructor. econstructor.
    + apply typing_shift. eassumption.
    + constructor. reflexivity.
  - econstructor.
    + econstructor. eassumption.
    + econstructor. eassumption.
  - constructor.
Qed.

Theorem typing_red_beta Γ t u A :
  Γ ⊢ t : A →
  t →β u →
  Γ ⊢ u : A.
Proof.
  intros ht h. induction h in Γ, A, ht |- *.
  all: inversion ht; subst.
  all: repeat match goal with
  | h : _ ⊢ lam _ _ : _ |- _ => inversion h; subst; clear h
  | h : _ ⊢ pair _ _ : _ |- _ => inversion h; subst; clear h
  | h : _ ⊢ succ _ : _ |- _ => inversion h; subst; clear h
  end.
  all: try solve [ eauto using typing ].
  - eapply typing_subst_one. all: eassumption.
  - eapply typing_subst_two. 1,2: eassumption.
    constructor. all: assumption.
Qed.

Corollary typing_red_beta_star Γ t u A :
  Γ ⊢ t : A →
  t →β* u →
  Γ ⊢ u : A.
Proof.
  intros ht h. induction h.
  - eapply typing_red_beta. all: eassumption.
  - assumption.
  - eauto.
Qed.

Theorem red_eta_typing Γ t u A :
  Γ ⊢ t →η u : A →
  Γ ⊢ t : A ∧ Γ ⊢ u : A.
Proof.
  intros h. induction h.
  all: try solve [ intuition (econstructor ; eauto) ].
  split.
  - assumption.
  - apply typing_eta_exp. all: assumption.
Qed.

Lemma red_beta_eta_typing Γ t u A :
  Γ ⊢ t →βη u : A →
  Γ ⊢ t : A ∧ Γ ⊢ u : A.
Proof.
  intros [].
  - split.
    + assumption.
    + eapply typing_red_beta. all: eassumption.
  - apply red_eta_typing. assumption.
Qed.

Corollary red_beta_eta_star_typing Γ t u A :
  Γ ⊢ t : A →
  Γ ⊢ t →βη* u : A →
  Γ ⊢ u : A.
Proof.
  intros ht h. induction h.
  - eapply red_beta_eta_typing. eassumption.
  - assumption.
  - eauto.
Qed.

(** * Renaming *)

Lemma red_beta_ren ρ t u :
  t →β u →
  ρ ⋅ t →β ρ ⋅ u.
Proof.
  intros h. induction h in ρ |- *.
  all: try solve [ cbn ; constructor ; eauto ].
  - cbn. replace (ρ ⋅ t <[ u .. ]) with ((upRen_term_term ρ ⋅ t) <[ (ρ ⋅ u) .. ]).
    + constructor.
    + rasimpl. reflexivity.
  - cbn. replace (ρ ⋅ b <[ scons (rec A n a b) (n ..) ])
      with ((upRen_term_term (upRen_term_term ρ) ⋅ b) <[ scons (ρ ⋅ rec A n a b) ((ρ ⋅ n) ..) ]).
    + constructor.
    + asimpl. reflexivity.
Qed.

Lemma red_eta_typing_l Γ t u A :
  Γ ⊢ t →η u : A →
  Γ ⊢ t : A.
Proof.
  intros h. apply red_eta_typing in h. intuition auto.
Qed.

Lemma red_eta_typing_r Γ t u A :
  Γ ⊢ t →η u : A →
  Γ ⊢ u : A.
Proof.
  intros h. apply red_eta_typing in h. intuition auto.
Qed.
