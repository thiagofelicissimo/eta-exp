From Stdlib Require Import Utf8.

(** Simple types: base types, natural numbers, and the negative types
    (arrows, products and unit), which are the ones with an η-rule. *)

Inductive ty :=
| tBase (n : nat)
| tNat
| tArr (A B : ty)
| tProd (A B : ty)
| tUnit.

Declare Scope ty_scope.
Delimit Scope ty_scope with ty.
Bind Scope ty_scope with ty.

Notation "A ⇒ B" := (tArr A B) (at level 55, right associativity) : ty_scope.
Notation "A ⊗ B" := (tProd A B) (at level 50, left associativity) : ty_scope.

Open Scope ty_scope.
