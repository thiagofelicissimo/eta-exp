(** Notations for substitutions and renamings

  They replace those of Autosubst that are incompatible with list notation, which are
  removed from Ast.v when it is generated (see the Makefile).

*)

From Stdlib Require Import Utf8 List.
From DTT Require Import core unscoped RAsimpl Levels.
From DTT Require Ast.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.

Module Make (Import L : Levels).

Module Export AstL := Ast.Make L.


Import ListNotations.

Notation "a ⋅ x" :=
  (ren_term a x) (at level 20, right associativity) : subst_scope.

Notation "t <[ s ]" :=
  (subst_term s t) (at level 10, right associativity) : subst_scope.

Notation "↑" := (shift) : subst_scope.

Notation "s '..'" := (scons s ids) (at level 1, format "s ..") : subst_scope.

Ltac autosubst_unfold :=
  unfold Ren_term, upRen_term_term, Subst_term, VarInstance_term.

Ltac resubst :=
  rewrite ?renRen_term, ?renSubst_term, ?substRen_term, ?substSubst_term.

Ltac ssimpl :=
  asimpl ;
  autosubst_unfold ;
  asimpl ;
  repeat unfold_funcomp ;
  resubst ;
  asimpl ;
  repeat unfold_funcomp.

End Make.
