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
Definition first0 : Row := [1;1].
Definition second0 : Row := [4;4;4;4;4;4].
Definition shape0 : Row := [2;3;3;3].
Definition even0 : Row := [2].
Definition odd0 : Row := [2;2;2].
Theorem case_0 : promises first0 second0 shape0 even0 odd0 2 11 5.
Proof. exact (showYes first0 second0 shape0 even0 odd0 2 11 5 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition first1 : Row := [2;2].
Definition second1 : Row := [8;8;8;8;8;8].
Theorem case_1 : ~ Possible first1 second1.
Proof. exact (showNo first1 second1 eq_refl). Qed.
Definition first2 : Row := [].
Definition second2 : Row := [2;2;2;2;4;4;6;6].
Definition shape2 : Row := [3;3;7].
Definition even2 : Row := [].
Definition odd2 : Row := [2;2;4].
Theorem case_2 : promises first2 second2 shape2 even2 odd2 1 13 6.
Proof. exact (showYes first2 second2 shape2 even2 odd2 1 13 6 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition first3 : Row := [].
Definition second3 : Row := [2;2;3;3;3;3;4;4].
Definition shape3 : Row := [3;5;5].
Definition even3 : Row := [].
Definition odd3 : Row := [2;3;3].
Theorem case_3 : promises first3 second3 shape3 even3 odd3 1 13 6.
Proof. exact (showYes first3 second3 shape3 even3 odd3 1 13 6 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition first4 : Row := [8;8;16;16;24;24;24;24;24;24;24;24;32;32;40;40].
Definition second4 : Row := [96;96;96;96;96;96].
Definition shape4 : Row := [2;2;2;3;3;3;10].
Definition even4 : Row := [2;2;2;6].
Definition odd4 : Row := [2;2;2].
Theorem case_4 : promises first4 second4 shape4 even4 odd4 48 25 12.
Proof. exact (showYes first4 second4 shape4 even4 odd4 48 25 12 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition first5 : Row := [12;12;12;12;16;16;24;24;24;24;32;32;36;36;36;36].
Definition second5 : Row := [96;96;96;96;96;96].
Definition shape5 : Row := [3;3;3;4;6;6].
Definition even5 : Row := [3;4;4].
Definition odd5 : Row := [2;2;2].
Theorem case_5 : promises first5 second5 shape5 even5 odd5 48 25 12.
Proof. exact (showYes first5 second5 shape5 even5 odd5 48 25 12 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition first6 : Row := [].
Definition second6 : Row := [2;2;5;5;5;5;8;8;8;8;9;9].
Definition shape6 : Row := [3;9;9].
Definition even6 : Row := [].
Definition odd6 : Row := [2;5;5].
Theorem case_6 : promises first6 second6 shape6 even6 odd6 1 21 10.
Proof. exact (showYes first6 second6 shape6 even6 odd6 1 21 10 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition first7 : Row := [].
Definition second7 : Row := [3;3;3;3;4;4;6;6;10;10;12;12].
Definition shape7 : Row := [5;5;11].
Definition even7 : Row := [].
Definition odd7 : Row := [3;3;6].
Theorem case_7 : promises first7 second7 shape7 even7 odd7 1 21 10.
Proof. exact (showYes first7 second7 shape7 even7 odd7 1 21 10 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition first8 : Row := [6;4;2;4;4;2;4;6].
Definition second8 : Row := [16;24;32;24;24;16;32;24].
Definition shape8 : Row := [2;3;5;5;6].
Definition even8 : Row := [2;4].
Definition odd8 : Row := [2;3;3].
Theorem case_8 : promises first8 second8 shape8 even8 odd8 8 21 10.
Proof. exact (showYes first8 second8 shape8 even8 odd8 8 21 10 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition first9 : Row := [2;2;4;4;4;4;6;6].
Definition second9 : Row := [16;16;16;16;16;16].
Definition shape9 : Row := [2;3;3;3;6].
Definition even9 : Row := [2;4].
Definition odd9 : Row := [2;2;2].
Theorem case_9 : promises first9 second9 shape9 even9 odd9 8 17 8.
Proof. exact (showYes first9 second9 shape9 even9 odd9 8 17 8 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition first10 : Row := [6;4;2;4;4;2;4;6].
Definition second10 : Row := [16;24;16;32;24;24;16;32;24;16].
Theorem case_10 : ~ Possible first10 second10.
Proof. exact (showNo first10 second10 eq_refl). Qed.
Definition first11 : Row := [].
Definition second11 : Row := [2;2;2;2;2].
Theorem case_11 : ~ Possible first11 second11.
Proof. exact (showNo first11 second11 eq_refl). Qed.
Definition first12 : Row := [].
Definition second12 : Row := [2;2;2;2;2;2;2;2].
Theorem case_12 : ~ Possible first12 second12.
Proof. exact (showNo first12 second12 eq_refl). Qed.
Definition first13 : Row := [2;3].
Definition second13 : Row := [10;10;10;10;10;10].
Theorem case_13 : ~ Possible first13 second13.
Proof. exact (showNo first13 second13 eq_refl). Qed.
Definition first14 : Row := [1;1;1;2].
Definition second14 : Row := [6;6;6;6;6;6].
Theorem case_14 : ~ Possible first14 second14.
Proof. exact (showNo first14 second14 eq_refl). Qed.
Definition first15 : Row := [].
Definition second15 : Row := [17;17].
Theorem case_15 : ~ Possible first15 second15.
Proof. exact (showNo first15 second15 eq_refl). Qed.
Definition first16 : Row := [].
Definition second16 : Row := [].
Theorem case_16 : ~ Possible first16 second16.
Proof. exact (showNo first16 second16 eq_refl). Qed.
