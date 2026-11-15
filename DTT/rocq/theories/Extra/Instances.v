(** * Instance of the extra results

  The extra results are instantiated with the hierarchy of the report, where levels are
  natural numbers (Instances.v). *)

From Stdlib Require Import Utf8.
From DTT Require Import Instances.
From DTT.Extra Require Postponement.

Module DTTExtraNat := Postponement.Make NatLevels.

(** The extra results are closed under the global context: no axioms. *)

Print Assumptions DTTExtraNat.confluence.
Print Assumptions DTTExtraNat.church_rosser.
Print Assumptions DTTExtraNat.parallel_postponement.
Print Assumptions DTTExtraNat.postponement_gen.
Print Assumptions DTTExtraNat.postponement_nf.
