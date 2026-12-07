(** * Instance of the extra results

  The extra results are instantiated with the hierarchy of the report, where levels are
  natural numbers (Instances.v). *)

From Stdlib Require Import Utf8.
From DTT Require Import Instances.
From DTT.Extra Require Postponement.

Module DTTExtraNat := Postponement.Make NatLevels UnitsOn.

(** The extra results are closed under the global context: no axioms. *)

Module ExtraNatAssumptions.
  Import DTTExtraNat.
  Print Assumptions confluence.
  Print Assumptions church_rosser.
  Print Assumptions parallel_postponement.
  Print Assumptions postponement_gen.
  Print Assumptions postponement_nf.
End ExtraNatAssumptions.
