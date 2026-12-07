(** * Lifts of types to higher universes (Remark 2.5)

  With unit types at every level, a type [A] at level [i] can be lifted to any level [j]
  above [i], as the dependent pair type of the unit type at level [j] and of [A]. The
  levels are those of any level structure, ordered by [i ≤ j] when [j ∨ i = j]. This
  file comes after BasicMetaTheory.v (Proposition 2.6), whose weakening and validity it
  uses. *)

From Stdlib Require Import Utf8.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require BasicMetaTheory.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export BasicMetaTheoryL := BasicMetaTheory.Make L U.

Set Default Goal Selector "!".

(** The order of the levels: [i ≤ j] when [j ∨ i = j], which makes [Lift i j A], a
  dependent pair type with domain at level [j] and codomain at level [i], a type at
  level [j]. For natural numbers, it is the usual order. *)
Definition lle (i j : level) := lmax j i = j.

(** [Lift^j(A)], [lift^j(a)] and [lower^j(t)], for [A] at level [i], where [x] is not
  free in [A]: [A] is weakened. *)
Definition Lift i j A := Sigma j i (Unit j) (S ⋅ A).
Definition lift i j A a := pair j i (Unit j) (S ⋅ A) (star j) a.
Definition lower i j A t := pi2 j i (Unit j) (S ⋅ A) t.

Section Lift.

Context (hon : unit_on = true).
Context Γ i j A (hle : lle i j) (hA : Γ ⊢< lsucc i > A : Sort i).

Lemma Unit_ty : Γ ⊢< lsucc j > Unit j : Sort j.
Proof. apply type_unit; eauto using validity_ty_ctx. Qed.

Lemma A_weak_ty : Γ ,, (j , Unit j) ⊢< lsucc i > S ⋅ A : Sort i.
Proof. eapply meta_conv; [eapply ty_weak; [exact hA | apply Unit_ty] | reflexivity]. Qed.

Lemma A_weak_subst u : (S ⋅ A) <[ u .. ] = A.
Proof. rasimpl. reflexivity. Qed.

(** Remark 2.5: [Γ ⊢ Lift^j(A) : U_j] *)
Lemma type_Lift : Γ ⊢< lsucc j > Lift i j A : Sort j.
Proof.
  pose proof (type_sigma _ _ _ _ _ Unit_ty A_weak_ty) as h.
  rewrite hle in h. exact h.
Qed.

(** Remark 2.5: [Γ ⊢_j lift^j(a) : Lift^j(A)] *)
Lemma type_lift a : Γ ⊢< i > a : A → Γ ⊢< j > lift i j A a : Lift i j A.
Proof.
  intros ha.
  assert (h : Γ ⊢< lmax j i > lift i j A a : Lift i j A).
  { apply type_pair.
    - apply Unit_ty.
    - apply A_weak_ty.
    - apply type_star; eauto using validity_ty_ctx.
    - rewrite A_weak_subst. exact ha. }
  rewrite hle in h. exact h.
Qed.

Lemma Lift_lmax t : Γ ⊢< j > t : Lift i j A → Γ ⊢< lmax j i > t : Lift i j A.
Proof. rewrite hle. auto. Qed.

(** Remark 2.5: [Γ ⊢_i lower^j(t) : A] *)
Lemma type_lower t : Γ ⊢< j > t : Lift i j A → Γ ⊢< i > lower i j A t : A.
Proof.
  intros ht. eapply meta_conv.
  - apply type_pi2; [apply Unit_ty | apply A_weak_ty | apply Lift_lmax, ht].
  - apply A_weak_subst.
Qed.

(** Remark 2.5: the β-rule [Γ ⊢_i lower^j(lift^j(a)) ≡ a : A], which is the β-rule of
  the second projection *)
Lemma Lift_beta a : Γ ⊢< i > a : A → Γ ⊢< i > lower i j A (lift i j A a) ≡ a : A.
Proof.
  intros ha. eapply meta_conv_conv.
  - apply conv_pi2pair.
    + apply Unit_ty.
    + apply A_weak_ty.
    + apply type_star; eauto using validity_ty_ctx.
    + rewrite A_weak_subst. exact ha.
  - apply A_weak_subst.
Qed.

(** Remark 2.5: the η-rule [Γ ⊢_j lift^j(lower^j(t)) ≡ t : Lift^j(A)], by the η-rules
  of Σ and of the unit type *)
Lemma Lift_eta t : Γ ⊢< j > t : Lift i j A → Γ ⊢< j > lift i j A (lower i j A t) ≡ t : Lift i j A.
Proof.
  intros ht. apply Lift_lmax in ht.
  assert (h : Γ ⊢< lmax j i > lift i j A (lower i j A t) ≡ t : Lift i j A).
  { eapply conv_trans; [|apply conv_sym, conv_eta_sigma].
    - apply conv_pair.
      + apply Unit_ty.
      + apply conv_refl, Unit_ty.
      + apply conv_refl, A_weak_ty.
      + apply conv_sym, conv_eta_unit; [exact hon|].
        apply type_pi1; [apply Unit_ty | apply A_weak_ty | exact ht].
      + apply conv_refl. rewrite A_weak_subst.
        eapply meta_conv; [apply type_pi2; [apply Unit_ty | apply A_weak_ty | exact ht]|].
        apply A_weak_subst.
    - apply Unit_ty.
    - apply A_weak_ty.
    - exact ht. }
  rewrite hle in h. exact h.
Qed.

End Lift.

End Make.
