From Stdlib Require Import Arith List.
Import ListNotations.
Require Import BlindTables.

Definition realize (r s : Row) := map (fun a => 2*(a-1)) r ++ map (fun a => 2*a-1) s.
Definition promises (u v t r s:Row) (m n k:nat) : Prop :=
  Explains r s u v /\ timesAll r=m /\ sameBag t (realize r s) /\ Drawers r s=n /\ n/2=k /\
  Accept u v=true /\ forall a b, Explains a b u v -> sameBag a r /\ sameBag b s.

Lemma showYes (u v t r s:Row) (m n k:nat)
    (c:Check r s u v=true) (q:timesAll r=m) (l:bagTest t (realize r s)=true)
    (d:Drawers r s=n) (h:n/2=k) : promises u v t r s m n k.
Proof.
  pose proof (proj1 (test_law r s u v) c) as e.
  split;[exact e|]. split;[exact q|]. split;[apply equality_law,l|].
  split;[exact d|]. split;[exact h|]. split.
  - apply exact_law. exists r,s. exact e.
  - intros a b f. exact (only_law a b r s u v f e).
Qed.

Lemma showNo (u v:Row) (h:Accept u v=false) : ~ Possible u v.
Proof. apply refuse_law,h. Qed.
Definition first0 : Row := [6;4;2;4;4;2;4;6].
Definition second0 : Row := [16;24;32;24;24;16;32;24].
Definition shape0 : Row := [2;3;5;5;6].
Definition even0 : Row := [2;4].
Definition odd0 : Row := [2;3;3].
Theorem case_0 : promises first0 second0 shape0 even0 odd0 8 21 10.
Proof. exact (showYes first0 second0 shape0 even0 odd0 8 21 10 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
