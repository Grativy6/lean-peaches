(* The exact price for the entire census and the extra block. *)
From Stdlib Require Import ZArith.
Require Import CensusReader EarlyCounts PrefixProof0 PrefixProof1 PrefixProof2 PrefixProof3
    PrefixProof4 PrefixProof5 PrefixProof6 PrefixProof7 PrefixProof8.

Theorem first_range : claim 0 2049 losses.
Proof. exact (join _ _ _ _ EarlyCounts.first (join _ _ _ _ entire0 (join _ _ _ _ entire1 (join _ _ _ _ entire2 (join _ _ _ _ entire3 (join _ _ _ _ entire4 (join _ _ _ _ entire5 (join _ _ _ _ entire6 entire7)))))))). Qed.
Theorem wide_range : claim (Z.to_nat 6063) (Z.to_nat 6107) losses.
Proof. exact entire8. Qed.
