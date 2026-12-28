From Stdlib Require Import Arith Bool List.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall FragilePositions.

Definition putFirst (w:Bits) := atB w 7 :: firstn 7 w.
Definition confirm (i:nat) (r:Row) := map (fun j=>Digit (Rate i j)) r.
Definition checkedEvent (i e:nat) (p:Row) (wire:Bits) (t:nat) (u a v b c:Row) :=
  i<8 /\ e<28 /\ BadPositions e=p /\ length wire=8 /\
  Delivered i e=putFirst wire /\ Channel (putFirst wire)=t /\ Origins (putFirst wire)=u /\
  LocalCall (putFirst wire)=a /\ confirm i a=v /\
  FromWire (putFirst wire)=b /\ confirm i b=c /\
  (forall f, Honors f -> EveryMix f -> length b<=CountAt f i e) /\
  (forall f, Honors f -> length a<=CountAt f i e).

Lemma certify (i e:nat) (p:Row) (wire:Bits) (t:nat) (u a v b c:Row)
    (si:(i<?8)=true) (se:(e<?28)=true) (pp:BadPositions e=p)
    (k:length wire=8) (x:Delivered i e=putFirst wire)
    (l:Channel (putFirst wire)=t) (m:Origins (putFirst wire)=u)
    (y:LocalCall (putFirst wire)=a) (z:confirm i a=v)
    (q:FromWire (putFirst wire)=b) (r:confirm i b=c) :
    checkedEvent i e p wire t u a v b c.
Proof.
  apply Nat.ltb_lt in si,se.
  unfold checkedEvent. repeat apply conj;try assumption.
  - intros f h g.
    assert (bl:length b=Tariff e) by (rewrite <-q,<-x;exact (achieved_law _ _ si se)).
    rewrite bl. exact (pointwise_law _ _ _ h g si se).
  - intros f h. rewrite <-y,<-x. exact (local_floor_law _ _ _ h si se).
Qed.
Theorem case_0 : checkedEvent 0 0 [7;6] [true;true;true;true;true;true;false;false] 1 [0] [] [] [1;2;4] [0;1;1].
Proof. exact (certify 0 0 [7;6] [true;true;true;true;true;true;false;false] 1 [0] [] [] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_1 : checkedEvent 1 0 [7;6] [true;false;false;true;true;false;true;false] 1 [1;4;5] [1;2] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 0 [7;6] [true;false;false;true;true;false;true;false] 1 [1;4;5] [1;2] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_2 : checkedEvent 2 0 [7;6] [true;false;true;false;false;true;true;false] 1 [2;4;6] [4;7] [0;0] [1;2;4] [1;1;0].
Proof. exact (certify 2 0 [7;6] [true;false;true;false;false;true;true;false] 1 [2;4;6] [4;7] [0;0] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_3 : checkedEvent 3 0 [7;6] [true;false;true;false;true;false;false;true] 1 [3;5;6] [4;7] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 0 [7;6] [true;false;true;false;true;false;false;true] 1 [3;5;6] [4;7] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_4 : checkedEvent 4 0 [7;6] [false;true;false;true;false;true;true;false] 1 [1;2;4] [4;7] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 0 [7;6] [false;true;false;true;false;true;true;false] 1 [1;2;4] [4;7] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_5 : checkedEvent 5 0 [7;6] [false;true;false;true;true;false;false;true] 1 [1;3;5] [4;7] [1;1] [1;2;4] [0;0;1].
Proof. exact (certify 5 0 [7;6] [false;true;false;true;true;false;false;true] 1 [1;3;5] [4;7] [1;1] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_6 : checkedEvent 6 0 [7;6] [false;true;true;false;false;true;false;true] 1 [2;3;6] [1;2] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 0 [7;6] [false;true;true;false;false;true;false;true] 1 [2;3;6] [1;2] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_7 : checkedEvent 7 0 [7;6] [false;false;false;false;false;false;true;true] 1 [7] [] [] [1;2;4] [1;0;0].
Proof. exact (certify 7 0 [7;6] [false;false;false;false;false;false;true;true] 1 [7] [] [] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_8 : checkedEvent 0 1 [5;4] [false;false;false;false;true;true;false;false] 1 [0] [] [] [1;2;4] [0;1;1].
Proof. exact (certify 0 1 [5;4] [false;false;false;false;true;true;false;false] 1 [0] [] [] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_9 : checkedEvent 1 1 [5;4] [false;true;true;false;true;false;true;false] 1 [1;2;3] [1;2] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 1 [5;4] [false;true;true;false;true;false;true;false] 1 [1;2;3] [1;2] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_10 : checkedEvent 2 1 [5;4] [false;true;false;true;false;true;true;false] 1 [1;2;4] [4;7] [0;0] [1;2;4] [1;1;0].
Proof. exact (certify 2 1 [5;4] [false;true;false;true;false;true;true;false] 1 [1;2;4] [4;7] [0;0] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_11 : checkedEvent 3 1 [5;4] [false;true;false;true;true;false;false;true] 1 [1;3;5] [4;7] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 1 [5;4] [false;true;false;true;true;false;false;true] 1 [1;3;5] [4;7] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_12 : checkedEvent 4 1 [5;4] [true;false;true;false;false;true;true;false] 1 [2;4;6] [4;7] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 1 [5;4] [true;false;true;false;false;true;true;false] 1 [2;4;6] [4;7] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_13 : checkedEvent 5 1 [5;4] [true;false;true;false;true;false;false;true] 1 [3;5;6] [4;7] [1;1] [1;2;4] [0;0;1].
Proof. exact (certify 5 1 [5;4] [true;false;true;false;true;false;false;true] 1 [3;5;6] [4;7] [1;1] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_14 : checkedEvent 6 1 [5;4] [true;false;false;true;false;true;false;true] 1 [4;5;6] [1;2] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 1 [5;4] [true;false;false;true;false;true;false;true] 1 [4;5;6] [1;2] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_15 : checkedEvent 7 1 [5;4] [true;true;true;true;false;false;true;true] 1 [7] [] [] [1;2;4] [1;0;0].
Proof. exact (certify 7 1 [5;4] [true;true;true;true;false;false;true;true] 1 [7] [] [] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_16 : checkedEvent 0 2 [3;2] [false;false;true;true;false;false;false;false] 1 [0] [] [] [1;2;4] [0;1;1].
Proof. exact (certify 0 2 [3;2] [false;false;true;true;false;false;false;false] 1 [0] [] [] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_17 : checkedEvent 1 2 [3;2] [false;true;false;true;false;true;true;false] 1 [1;2;4] [4;7] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 2 [3;2] [false;true;false;true;false;true;true;false] 1 [1;2;4] [4;7] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_18 : checkedEvent 2 2 [3;2] [false;true;true;false;true;false;true;false] 1 [1;2;3] [1;2] [1;1] [1;2;4] [1;1;0].
Proof. exact (certify 2 2 [3;2] [false;true;true;false;true;false;true;false] 1 [1;2;3] [1;2] [1;1] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_19 : checkedEvent 3 2 [3;2] [false;true;true;false;false;true;false;true] 1 [2;3;6] [1;2] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 2 [3;2] [false;true;true;false;false;true;false;true] 1 [2;3;6] [1;2] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_20 : checkedEvent 4 2 [3;2] [true;false;false;true;true;false;true;false] 1 [1;4;5] [1;2] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 2 [3;2] [true;false;false;true;true;false;true;false] 1 [1;4;5] [1;2] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_21 : checkedEvent 5 2 [3;2] [true;false;false;true;false;true;false;true] 1 [4;5;6] [1;2] [0;0] [1;2;4] [0;0;1].
Proof. exact (certify 5 2 [3;2] [true;false;false;true;false;true;false;true] 1 [4;5;6] [1;2] [0;0] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_22 : checkedEvent 6 2 [3;2] [true;false;true;false;true;false;false;true] 1 [3;5;6] [4;7] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 2 [3;2] [true;false;true;false;true;false;false;true] 1 [3;5;6] [4;7] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_23 : checkedEvent 7 2 [3;2] [true;true;false;false;true;true;true;true] 1 [7] [] [] [1;2;4] [1;0;0].
Proof. exact (certify 7 2 [3;2] [true;true;false;false;true;true;true;true] 1 [7] [] [] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_24 : checkedEvent 0 3 [1;0] [false;false;true;true;true;true;true;true] 1 [0] [] [] [1;2;4] [0;1;1].
Proof. exact (certify 0 3 [1;0] [false;false;true;true;true;true;true;true] 1 [0] [] [] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_25 : checkedEvent 1 3 [1;0] [false;true;false;true;true;false;false;true] 1 [1;3;5] [4;7] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 3 [1;0] [false;true;false;true;true;false;false;true] 1 [1;3;5] [4;7] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_26 : checkedEvent 2 3 [1;0] [false;true;true;false;false;true;false;true] 1 [2;3;6] [1;2] [1;1] [1;2;4] [1;1;0].
Proof. exact (certify 2 3 [1;0] [false;true;true;false;false;true;false;true] 1 [2;3;6] [1;2] [1;1] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_27 : checkedEvent 3 3 [1;0] [false;true;true;false;true;false;true;false] 1 [1;2;3] [1;2] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 3 [1;0] [false;true;true;false;true;false;true;false] 1 [1;2;3] [1;2] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_28 : checkedEvent 4 3 [1;0] [true;false;false;true;false;true;false;true] 1 [4;5;6] [1;2] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 3 [1;0] [true;false;false;true;false;true;false;true] 1 [4;5;6] [1;2] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_29 : checkedEvent 5 3 [1;0] [true;false;false;true;true;false;true;false] 1 [1;4;5] [1;2] [0;0] [1;2;4] [0;0;1].
Proof. exact (certify 5 3 [1;0] [true;false;false;true;true;false;true;false] 1 [1;4;5] [1;2] [0;0] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_30 : checkedEvent 6 3 [1;0] [true;false;true;false;false;true;true;false] 1 [2;4;6] [4;7] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 3 [1;0] [true;false;true;false;false;true;true;false] 1 [2;4;6] [4;7] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_31 : checkedEvent 7 3 [1;0] [true;true;false;false;false;false;false;false] 1 [7] [] [] [1;2;4] [1;0;0].
Proof. exact (certify 7 3 [1;0] [true;true;false;false;false;false;false;false] 1 [7] [] [] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_32 : checkedEvent 0 4 [7;5] [true;false;false;true;true;true;false;false] 2 [0;4;5] [1;2] [0;1] [1;2;4] [0;1;1].
Proof. exact (certify 0 4 [7;5] [true;false;false;true;true;true;false;false] 2 [0;4;5] [1;2] [0;1] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_33 : checkedEvent 1 4 [7;5] [true;true;true;true;true;false;true;false] 2 [1] [] [] [1;2;4] [1;0;1].
Proof. exact (certify 1 4 [7;5] [true;true;true;true;true;false;true;false] 2 [1] [] [] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_34 : checkedEvent 2 4 [7;5] [true;true;false;false;false;true;true;false] 2 [2;4;7] [4;7] [0;0] [1;2;4] [1;1;0].
Proof. exact (certify 2 4 [7;5] [true;true;false;false;false;true;true;false] 2 [2;4;7] [4;7] [0;0] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_35 : checkedEvent 3 4 [7;5] [true;true;false;false;true;false;false;true] 2 [3;5;7] [4;7] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 4 [7;5] [true;true;false;false;true;false;false;true] 2 [3;5;7] [4;7] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_36 : checkedEvent 4 4 [7;5] [false;false;true;true;false;true;true;false] 2 [0;2;4] [4;7] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 4 [7;5] [false;false;true;true;false;true;true;false] 2 [0;2;4] [4;7] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_37 : checkedEvent 5 4 [7;5] [false;false;true;true;true;false;false;true] 2 [0;3;5] [4;7] [1;1] [1;2;4] [0;0;1].
Proof. exact (certify 5 4 [7;5] [false;false;true;true;true;false;false;true] 2 [0;3;5] [4;7] [1;1] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_38 : checkedEvent 6 4 [7;5] [false;false;false;false;false;true;false;true] 2 [6] [] [] [1;2;4] [0;1;0].
Proof. exact (certify 6 4 [7;5] [false;false;false;false;false;true;false;true] 2 [6] [] [] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_39 : checkedEvent 7 4 [7;5] [false;true;true;false;false;false;true;true] 2 [2;3;7] [1;2] [1;0] [1;2;4] [1;0;0].
Proof. exact (certify 7 4 [7;5] [false;true;true;false;false;false;true;true] 2 [2;3;7] [1;2] [1;0] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_40 : checkedEvent 0 5 [6;4] [false;true;true;false;true;true;false;false] 2 [0;2;3] [1;2] [0;1] [1;2;4] [0;1;1].
Proof. exact (certify 0 5 [6;4] [false;true;true;false;true;true;false;false] 2 [0;2;3] [1;2] [0;1] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_41 : checkedEvent 1 5 [6;4] [false;false;false;false;true;false;true;false] 2 [1] [] [] [1;2;4] [1;0;1].
Proof. exact (certify 1 5 [6;4] [false;false;false;false;true;false;true;false] 2 [1] [] [] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_42 : checkedEvent 2 5 [6;4] [false;false;true;true;false;true;true;false] 2 [0;2;4] [4;7] [0;0] [1;2;4] [1;1;0].
Proof. exact (certify 2 5 [6;4] [false;false;true;true;false;true;true;false] 2 [0;2;4] [4;7] [0;0] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_43 : checkedEvent 3 5 [6;4] [false;false;true;true;true;false;false;true] 2 [0;3;5] [4;7] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 5 [6;4] [false;false;true;true;true;false;false;true] 2 [0;3;5] [4;7] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_44 : checkedEvent 4 5 [6;4] [true;true;false;false;false;true;true;false] 2 [2;4;7] [4;7] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 5 [6;4] [true;true;false;false;false;true;true;false] 2 [2;4;7] [4;7] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_45 : checkedEvent 5 5 [6;4] [true;true;false;false;true;false;false;true] 2 [3;5;7] [4;7] [1;1] [1;2;4] [0;0;1].
Proof. exact (certify 5 5 [6;4] [true;true;false;false;true;false;false;true] 2 [3;5;7] [4;7] [1;1] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_46 : checkedEvent 6 5 [6;4] [true;true;true;true;false;true;false;true] 2 [6] [] [] [1;2;4] [0;1;0].
Proof. exact (certify 6 5 [6;4] [true;true;true;true;false;true;false;true] 2 [6] [] [] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_47 : checkedEvent 7 5 [6;4] [true;false;false;true;false;false;true;true] 2 [4;5;7] [1;2] [1;0] [1;2;4] [1;0;0].
Proof. exact (certify 7 5 [6;4] [true;false;false;true;false;false;true;true] 2 [4;5;7] [1;2] [1;0] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_48 : checkedEvent 0 6 [3;1] [false;false;true;true;false;true;true;false] 2 [0;2;4] [4;7] [1;0] [1;2;4] [0;1;1].
Proof. exact (certify 0 6 [3;1] [false;false;true;true;false;true;true;false] 2 [0;2;4] [4;7] [1;0] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_49 : checkedEvent 1 6 [3;1] [false;true;false;true;false;false;false;false] 2 [1] [] [] [1;2;4] [1;0;1].
Proof. exact (certify 1 6 [3;1] [false;true;false;true;false;false;false;false] 2 [1] [] [] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_50 : checkedEvent 2 6 [3;1] [false;true;true;false;true;true;false;false] 2 [0;2;3] [1;2] [1;1] [1;2;4] [1;1;0].
Proof. exact (certify 2 6 [3;1] [false;true;true;false;true;true;false;false] 2 [0;2;3] [1;2] [1;1] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_51 : checkedEvent 3 6 [3;1] [false;true;true;false;false;false;true;true] 2 [2;3;7] [1;2] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 6 [3;1] [false;true;true;false;false;false;true;true] 2 [2;3;7] [1;2] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_52 : checkedEvent 4 6 [3;1] [true;false;false;true;true;true;false;false] 2 [0;4;5] [1;2] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 6 [3;1] [true;false;false;true;true;true;false;false] 2 [0;4;5] [1;2] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_53 : checkedEvent 5 6 [3;1] [true;false;false;true;false;false;true;true] 2 [4;5;7] [1;2] [0;0] [1;2;4] [0;0;1].
Proof. exact (certify 5 6 [3;1] [true;false;false;true;false;false;true;true] 2 [4;5;7] [1;2] [0;0] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_54 : checkedEvent 6 6 [3;1] [true;false;true;false;true;true;true;true] 2 [6] [] [] [1;2;4] [0;1;0].
Proof. exact (certify 6 6 [3;1] [true;false;true;false;true;true;true;true] 2 [6] [] [] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_55 : checkedEvent 7 6 [3;1] [true;true;false;false;true;false;false;true] 2 [3;5;7] [4;7] [0;1] [1;2;4] [1;0;0].
Proof. exact (certify 7 6 [3;1] [true;true;false;false;true;false;false;true] 2 [3;5;7] [4;7] [0;1] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_56 : checkedEvent 0 7 [2;0] [false;false;true;true;true;false;false;true] 2 [0;3;5] [4;7] [1;0] [1;2;4] [0;1;1].
Proof. exact (certify 0 7 [2;0] [false;false;true;true;true;false;false;true] 2 [0;3;5] [4;7] [1;0] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_57 : checkedEvent 1 7 [2;0] [false;true;false;true;true;true;true;true] 2 [1] [] [] [1;2;4] [1;0;1].
Proof. exact (certify 1 7 [2;0] [false;true;false;true;true;true;true;true] 2 [1] [] [] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_58 : checkedEvent 2 7 [2;0] [false;true;true;false;false;false;true;true] 2 [2;3;7] [1;2] [1;1] [1;2;4] [1;1;0].
Proof. exact (certify 2 7 [2;0] [false;true;true;false;false;false;true;true] 2 [2;3;7] [1;2] [1;1] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_59 : checkedEvent 3 7 [2;0] [false;true;true;false;true;true;false;false] 2 [0;2;3] [1;2] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 7 [2;0] [false;true;true;false;true;true;false;false] 2 [0;2;3] [1;2] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_60 : checkedEvent 4 7 [2;0] [true;false;false;true;false;false;true;true] 2 [4;5;7] [1;2] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 7 [2;0] [true;false;false;true;false;false;true;true] 2 [4;5;7] [1;2] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_61 : checkedEvent 5 7 [2;0] [true;false;false;true;true;true;false;false] 2 [0;4;5] [1;2] [0;0] [1;2;4] [0;0;1].
Proof. exact (certify 5 7 [2;0] [true;false;false;true;true;true;false;false] 2 [0;4;5] [1;2] [0;0] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_62 : checkedEvent 6 7 [2;0] [true;false;true;false;false;false;false;false] 2 [6] [] [] [1;2;4] [0;1;0].
Proof. exact (certify 6 7 [2;0] [true;false;true;false;false;false;false;false] 2 [6] [] [] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_63 : checkedEvent 7 7 [2;0] [true;true;false;false;false;true;true;false] 2 [2;4;7] [4;7] [0;1] [1;2;4] [1;0;0].
Proof. exact (certify 7 7 [2;0] [true;true;false;false;false;true;true;false] 2 [2;4;7] [4;7] [0;1] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_64 : checkedEvent 0 8 [7;4] [true;false;true;false;true;true;false;false] 3 [0;6] [4] [1] [1;4] [0;1].
Proof. exact (certify 0 8 [7;4] [true;false;true;false;true;true;false;false] 3 [0;6] [4] [1] [1;4] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_65 : checkedEvent 1 8 [7;4] [true;true;false;false;true;false;true;false] 3 [1;7] [4] [1] [1;4] [1;1].
Proof. exact (certify 1 8 [7;4] [true;true;false;false;true;false;true;false] 3 [1;7] [4] [1] [1;4] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_66 : checkedEvent 2 8 [7;4] [true;true;true;true;false;true;true;false] 3 [2;4] [4] [0] [1;4] [1;0].
Proof. exact (certify 2 8 [7;4] [true;true;true;true;false;true;true;false] 3 [2;4] [4] [0] [1;4] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_67 : checkedEvent 3 8 [7;4] [true;true;true;true;true;false;false;true] 3 [3;5] [4] [0] [1;4] [0;0].
Proof. exact (certify 3 8 [7;4] [true;true;true;true;true;false;false;true] 3 [3;5] [4] [0] [1;4] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_68 : checkedEvent 4 8 [7;4] [false;false;false;false;false;true;true;false] 3 [2;4] [4] [1] [1;4] [1;1].
Proof. exact (certify 4 8 [7;4] [false;false;false;false;false;true;true;false] 3 [2;4] [4] [1] [1;4] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_69 : checkedEvent 5 8 [7;4] [false;false;false;false;true;false;false;true] 3 [3;5] [4] [1] [1;4] [0;1].
Proof. exact (certify 5 8 [7;4] [false;false;false;false;true;false;false;true] 3 [3;5] [4] [1] [1;4] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_70 : checkedEvent 6 8 [7;4] [false;false;true;true;false;true;false;true] 3 [0;6] [4] [0] [1;4] [0;0].
Proof. exact (certify 6 8 [7;4] [false;false;true;true;false;true;false;true] 3 [0;6] [4] [0] [1;4] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_71 : checkedEvent 7 8 [7;4] [false;true;false;true;false;false;true;true] 3 [1;7] [4] [0] [1;4] [1;0].
Proof. exact (certify 7 8 [7;4] [false;true;false;true;false;false;true;true] 3 [1;7] [4] [0] [1;4] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_72 : checkedEvent 0 9 [6;5] [false;true;false;true;true;true;false;false] 3 [0;1] [1] [0] [1;4] [0;1].
Proof. exact (certify 0 9 [6;5] [false;true;false;true;true;true;false;false] 3 [0;1] [1] [0] [1;4] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_73 : checkedEvent 1 9 [6;5] [false;false;true;true;true;false;true;false] 3 [0;1] [1] [1] [1;4] [1;1].
Proof. exact (certify 1 9 [6;5] [false;false;true;true;true;false;true;false] 3 [0;1] [1] [1] [1;4] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_74 : checkedEvent 2 9 [6;5] [false;false;false;false;false;true;true;false] 3 [2;4] [4] [0] [1;4] [1;0].
Proof. exact (certify 2 9 [6;5] [false;false;false;false;false;true;true;false] 3 [2;4] [4] [0] [1;4] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_75 : checkedEvent 3 9 [6;5] [false;false;false;false;true;false;false;true] 3 [3;5] [4] [0] [1;4] [0;0].
Proof. exact (certify 3 9 [6;5] [false;false;false;false;true;false;false;true] 3 [3;5] [4] [0] [1;4] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_76 : checkedEvent 4 9 [6;5] [true;true;true;true;false;true;true;false] 3 [2;4] [4] [1] [1;4] [1;1].
Proof. exact (certify 4 9 [6;5] [true;true;true;true;false;true;true;false] 3 [2;4] [4] [1] [1;4] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_77 : checkedEvent 5 9 [6;5] [true;true;true;true;true;false;false;true] 3 [3;5] [4] [1] [1;4] [0;1].
Proof. exact (certify 5 9 [6;5] [true;true;true;true;true;false;false;true] 3 [3;5] [4] [1] [1;4] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_78 : checkedEvent 6 9 [6;5] [true;true;false;false;false;true;false;true] 3 [6;7] [1] [0] [1;4] [0;0].
Proof. exact (certify 6 9 [6;5] [true;true;false;false;false;true;false;true] 3 [6;7] [1] [0] [1;4] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_79 : checkedEvent 7 9 [6;5] [true;false;true;false;false;false;true;true] 3 [6;7] [1] [1] [1;4] [1;0].
Proof. exact (certify 7 9 [6;5] [true;false;true;false;false;false;true;true] 3 [6;7] [1] [1] [1;4] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_80 : checkedEvent 0 10 [3;0] [false;false;true;true;false;true;false;true] 3 [0;6] [4] [1] [1;4] [0;1].
Proof. exact (certify 0 10 [3;0] [false;false;true;true;false;true;false;true] 3 [0;6] [4] [1] [1;4] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_81 : checkedEvent 1 10 [3;0] [false;true;false;true;false;false;true;true] 3 [1;7] [4] [1] [1;4] [1;1].
Proof. exact (certify 1 10 [3;0] [false;true;false;true;false;false;true;true] 3 [1;7] [4] [1] [1;4] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_82 : checkedEvent 2 10 [3;0] [false;true;true;false;true;true;true;true] 3 [2;3] [1] [1] [1;4] [1;0].
Proof. exact (certify 2 10 [3;0] [false;true;true;false;true;true;true;true] 3 [2;3] [1] [1] [1;4] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_83 : checkedEvent 3 10 [3;0] [false;true;true;false;false;false;false;false] 3 [2;3] [1] [0] [1;4] [0;0].
Proof. exact (certify 3 10 [3;0] [false;true;true;false;false;false;false;false] 3 [2;3] [1] [0] [1;4] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_84 : checkedEvent 4 10 [3;0] [true;false;false;true;true;true;true;true] 3 [4;5] [1] [1] [1;4] [1;1].
Proof. exact (certify 4 10 [3;0] [true;false;false;true;true;true;true;true] 3 [4;5] [1] [1] [1;4] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_85 : checkedEvent 5 10 [3;0] [true;false;false;true;false;false;false;false] 3 [4;5] [1] [0] [1;4] [0;1].
Proof. exact (certify 5 10 [3;0] [true;false;false;true;false;false;false;false] 3 [4;5] [1] [0] [1;4] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_86 : checkedEvent 6 10 [3;0] [true;false;true;false;true;true;false;false] 3 [0;6] [4] [0] [1;4] [0;0].
Proof. exact (certify 6 10 [3;0] [true;false;true;false;true;true;false;false] 3 [0;6] [4] [0] [1;4] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_87 : checkedEvent 7 10 [3;0] [true;true;false;false;true;false;true;false] 3 [1;7] [4] [0] [1;4] [1;0].
Proof. exact (certify 7 10 [3;0] [true;true;false;false;true;false;true;false] 3 [1;7] [4] [0] [1;4] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_88 : checkedEvent 0 11 [2;1] [false;false;true;true;true;false;true;false] 3 [0;1] [1] [0] [1;4] [0;1].
Proof. exact (certify 0 11 [2;1] [false;false;true;true;true;false;true;false] 3 [0;1] [1] [0] [1;4] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_89 : checkedEvent 1 11 [2;1] [false;true;false;true;true;true;false;false] 3 [0;1] [1] [1] [1;4] [1;1].
Proof. exact (certify 1 11 [2;1] [false;true;false;true;true;true;false;false] 3 [0;1] [1] [1] [1;4] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_90 : checkedEvent 2 11 [2;1] [false;true;true;false;false;false;false;false] 3 [2;3] [1] [1] [1;4] [1;0].
Proof. exact (certify 2 11 [2;1] [false;true;true;false;false;false;false;false] 3 [2;3] [1] [1] [1;4] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_91 : checkedEvent 3 11 [2;1] [false;true;true;false;true;true;true;true] 3 [2;3] [1] [0] [1;4] [0;0].
Proof. exact (certify 3 11 [2;1] [false;true;true;false;true;true;true;true] 3 [2;3] [1] [0] [1;4] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_92 : checkedEvent 4 11 [2;1] [true;false;false;true;false;false;false;false] 3 [4;5] [1] [1] [1;4] [1;1].
Proof. exact (certify 4 11 [2;1] [true;false;false;true;false;false;false;false] 3 [4;5] [1] [1] [1;4] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_93 : checkedEvent 5 11 [2;1] [true;false;false;true;true;true;true;true] 3 [4;5] [1] [0] [1;4] [0;1].
Proof. exact (certify 5 11 [2;1] [true;false;false;true;true;true;true;true] 3 [4;5] [1] [0] [1;4] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_94 : checkedEvent 6 11 [2;1] [true;false;true;false;false;false;true;true] 3 [6;7] [1] [0] [1;4] [0;0].
Proof. exact (certify 6 11 [2;1] [true;false;true;false;false;false;true;true] 3 [6;7] [1] [0] [1;4] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_95 : checkedEvent 7 11 [2;1] [true;true;false;false;false;true;false;true] 3 [6;7] [1] [1] [1;4] [1;0].
Proof. exact (certify 7 11 [2;1] [true;true;false;false;false;true;false;true] 3 [6;7] [1] [1] [1;4] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_96 : checkedEvent 0 12 [7;3] [true;false;true;true;false;true;false;false] 4 [0;4;6] [4;7] [1;0] [1;2;4] [0;1;1].
Proof. exact (certify 0 12 [7;3] [true;false;true;true;false;true;false;false] 4 [0;4;6] [4;7] [1;0] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_97 : checkedEvent 1 12 [7;3] [true;true;false;true;false;false;true;false] 4 [1;4;7] [4;7] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 12 [7;3] [true;true;false;true;false;false;true;false] 4 [1;4;7] [4;7] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_98 : checkedEvent 2 12 [7;3] [true;true;true;false;true;true;true;false] 4 [2] [] [] [1;2;4] [1;1;0].
Proof. exact (certify 2 12 [7;3] [true;true;true;false;true;true;true;false] 4 [2] [] [] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_99 : checkedEvent 3 12 [7;3] [true;true;true;false;false;false;false;true] 4 [3;6;7] [1;2] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 12 [7;3] [true;true;true;false;false;false;false;true] 4 [3;6;7] [1;2] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_100 : checkedEvent 4 12 [7;3] [false;false;false;true;true;true;true;false] 4 [0;1;4] [1;2] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 12 [7;3] [false;false;false;true;true;true;true;false] 4 [0;1;4] [1;2] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_101 : checkedEvent 5 12 [7;3] [false;false;false;true;false;false;false;true] 4 [5] [] [] [1;2;4] [0;0;1].
Proof. exact (certify 5 12 [7;3] [false;false;false;true;false;false;false;true] 4 [5] [] [] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_102 : checkedEvent 6 12 [7;3] [false;false;true;false;true;true;false;true] 4 [0;3;6] [4;7] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 12 [7;3] [false;false;true;false;true;true;false;true] 4 [0;3;6] [4;7] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_103 : checkedEvent 7 12 [7;3] [false;true;false;false;true;false;true;true] 4 [1;3;7] [4;7] [0;1] [1;2;4] [1;0;0].
Proof. exact (certify 7 12 [7;3] [false;true;false;false;true;false;true;true] 4 [1;3;7] [4;7] [0;1] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_104 : checkedEvent 0 13 [6;2] [false;true;true;true;true;false;false;false] 4 [0;1;3] [1;2] [0;1] [1;2;4] [0;1;1].
Proof. exact (certify 0 13 [6;2] [false;true;true;true;true;false;false;false] 4 [0;1;3] [1;2] [0;1] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_105 : checkedEvent 1 13 [6;2] [false;false;false;true;true;true;true;false] 4 [0;1;4] [1;2] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 13 [6;2] [false;false;false;true;true;true;true;false] 4 [0;1;4] [1;2] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_106 : checkedEvent 2 13 [6;2] [false;false;true;false;false;false;true;false] 4 [2] [] [] [1;2;4] [1;1;0].
Proof. exact (certify 2 13 [6;2] [false;false;true;false;false;false;true;false] 4 [2] [] [] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_107 : checkedEvent 3 13 [6;2] [false;false;true;false;true;true;false;true] 4 [0;3;6] [4;7] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 13 [6;2] [false;false;true;false;true;true;false;true] 4 [0;3;6] [4;7] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_108 : checkedEvent 4 13 [6;2] [true;true;false;true;false;false;true;false] 4 [1;4;7] [4;7] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 13 [6;2] [true;true;false;true;false;false;true;false] 4 [1;4;7] [4;7] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_109 : checkedEvent 5 13 [6;2] [true;true;false;true;true;true;false;true] 4 [5] [] [] [1;2;4] [0;0;1].
Proof. exact (certify 5 13 [6;2] [true;true;false;true;true;true;false;true] 4 [5] [] [] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_110 : checkedEvent 6 13 [6;2] [true;true;true;false;false;false;false;true] 4 [3;6;7] [1;2] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 13 [6;2] [true;true;true;false;false;false;false;true] 4 [3;6;7] [1;2] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_111 : checkedEvent 7 13 [6;2] [true;false;false;false;false;true;true;true] 4 [4;6;7] [1;2] [1;0] [1;2;4] [1;0;0].
Proof. exact (certify 7 13 [6;2] [true;false;false;false;false;true;true;true] 4 [4;6;7] [1;2] [1;0] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_112 : checkedEvent 0 14 [5;1] [false;false;false;true;true;true;true;false] 4 [0;1;4] [1;2] [0;1] [1;2;4] [0;1;1].
Proof. exact (certify 0 14 [5;1] [false;false;false;true;true;true;true;false] 4 [0;1;4] [1;2] [0;1] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_113 : checkedEvent 1 14 [5;1] [false;true;true;true;true;false;false;false] 4 [0;1;3] [1;2] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 14 [5;1] [false;true;true;true;true;false;false;false] 4 [0;1;3] [1;2] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_114 : checkedEvent 2 14 [5;1] [false;true;false;false;false;true;false;false] 4 [2] [] [] [1;2;4] [1;1;0].
Proof. exact (certify 2 14 [5;1] [false;true;false;false;false;true;false;false] 4 [2] [] [] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_115 : checkedEvent 3 14 [5;1] [false;true;false;false;true;false;true;true] 4 [1;3;7] [4;7] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 14 [5;1] [false;true;false;false;true;false;true;true] 4 [1;3;7] [4;7] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_116 : checkedEvent 4 14 [5;1] [true;false;true;true;false;true;false;false] 4 [0;4;6] [4;7] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 14 [5;1] [true;false;true;true;false;true;false;false] 4 [0;4;6] [4;7] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_117 : checkedEvent 5 14 [5;1] [true;false;true;true;true;false;true;true] 4 [5] [] [] [1;2;4] [0;0;1].
Proof. exact (certify 5 14 [5;1] [true;false;true;true;true;false;true;true] 4 [5] [] [] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_118 : checkedEvent 6 14 [5;1] [true;false;false;false;false;true;true;true] 4 [4;6;7] [1;2] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 14 [5;1] [true;false;false;false;false;true;true;true] 4 [4;6;7] [1;2] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_119 : checkedEvent 7 14 [5;1] [true;true;true;false;false;false;false;true] 4 [3;6;7] [1;2] [1;0] [1;2;4] [1;0;0].
Proof. exact (certify 7 14 [5;1] [true;true;true;false;false;false;false;true] 4 [3;6;7] [1;2] [1;0] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_120 : checkedEvent 0 15 [4;0] [false;false;true;false;true;true;false;true] 4 [0;3;6] [4;7] [1;0] [1;2;4] [0;1;1].
Proof. exact (certify 0 15 [4;0] [false;false;true;false;true;true;false;true] 4 [0;3;6] [4;7] [1;0] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_121 : checkedEvent 1 15 [4;0] [false;true;false;false;true;false;true;true] 4 [1;3;7] [4;7] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 15 [4;0] [false;true;false;false;true;false;true;true] 4 [1;3;7] [4;7] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_122 : checkedEvent 2 15 [4;0] [false;true;true;true;false;true;true;true] 4 [2] [] [] [1;2;4] [1;1;0].
Proof. exact (certify 2 15 [4;0] [false;true;true;true;false;true;true;true] 4 [2] [] [] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_123 : checkedEvent 3 15 [4;0] [false;true;true;true;true;false;false;false] 4 [0;1;3] [1;2] [0;0] [1;2;4] [0;0;0].
Proof. exact (certify 3 15 [4;0] [false;true;true;true;true;false;false;false] 4 [0;1;3] [1;2] [0;0] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_124 : checkedEvent 4 15 [4;0] [true;false;false;false;false;true;true;true] 4 [4;6;7] [1;2] [1;1] [1;2;4] [1;1;1].
Proof. exact (certify 4 15 [4;0] [true;false;false;false;false;true;true;true] 4 [4;6;7] [1;2] [1;1] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_125 : checkedEvent 5 15 [4;0] [true;false;false;false;true;false;false;false] 4 [5] [] [] [1;2;4] [0;0;1].
Proof. exact (certify 5 15 [4;0] [true;false;false;false;true;false;false;false] 4 [5] [] [] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_126 : checkedEvent 6 15 [4;0] [true;false;true;true;false;true;false;false] 4 [0;4;6] [4;7] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 15 [4;0] [true;false;true;true;false;true;false;false] 4 [0;4;6] [4;7] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_127 : checkedEvent 7 15 [4;0] [true;true;false;true;false;false;true;false] 4 [1;4;7] [4;7] [0;1] [1;2;4] [1;0;0].
Proof. exact (certify 7 15 [4;0] [true;true;false;true;false;false;true;false] 4 [1;4;7] [4;7] [0;1] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_128 : checkedEvent 0 16 [7;2] [true;false;true;true;true;false;false;false] 5 [0;5] [2] [1] [1;2] [0;1].
Proof. exact (certify 0 16 [7;2] [true;false;true;true;true;false;false;false] 5 [0;5] [2] [1] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_129 : checkedEvent 1 16 [7;2] [true;true;false;true;true;true;true;false] 5 [1;4] [2] [0] [1;2] [1;0].
Proof. exact (certify 1 16 [7;2] [true;true;false;true;true;true;true;false] 5 [1;4] [2] [0] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_130 : checkedEvent 2 16 [7;2] [true;true;true;false;false;false;true;false] 5 [2;7] [2] [1] [1;2] [1;1].
Proof. exact (certify 2 16 [7;2] [true;true;true;false;false;false;true;false] 5 [2;7] [2] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_131 : checkedEvent 3 16 [7;2] [true;true;true;false;true;true;false;true] 5 [3;6] [2] [0] [1;2] [0;0].
Proof. exact (certify 3 16 [7;2] [true;true;true;false;true;true;false;true] 5 [3;6] [2] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_132 : checkedEvent 4 16 [7;2] [false;false;false;true;false;false;true;false] 5 [1;4] [2] [1] [1;2] [1;1].
Proof. exact (certify 4 16 [7;2] [false;false;false;true;false;false;true;false] 5 [1;4] [2] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_133 : checkedEvent 5 16 [7;2] [false;false;false;true;true;true;false;true] 5 [0;5] [2] [0] [1;2] [0;0].
Proof. exact (certify 5 16 [7;2] [false;false;false;true;true;true;false;true] 5 [0;5] [2] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_134 : checkedEvent 6 16 [7;2] [false;false;true;false;false;false;false;true] 5 [3;6] [2] [1] [1;2] [0;1].
Proof. exact (certify 6 16 [7;2] [false;false;true;false;false;false;false;true] 5 [3;6] [2] [1] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_135 : checkedEvent 7 16 [7;2] [false;true;false;false;false;true;true;true] 5 [2;7] [2] [0] [1;2] [1;0].
Proof. exact (certify 7 16 [7;2] [false;true;false;false;false;true;true;true] 5 [2;7] [2] [0] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_136 : checkedEvent 0 17 [6;3] [false;true;true;true;false;true;false;false] 5 [0;2] [4] [1] [1;2] [0;1].
Proof. exact (certify 0 17 [6;3] [false;true;true;true;false;true;false;false] 5 [0;2] [4] [1] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_137 : checkedEvent 1 17 [6;3] [false;false;false;true;false;false;true;false] 5 [1;4] [2] [0] [1;2] [1;0].
Proof. exact (certify 1 17 [6;3] [false;false;false;true;false;false;true;false] 5 [1;4] [2] [0] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_138 : checkedEvent 2 17 [6;3] [false;false;true;false;true;true;true;false] 5 [0;2] [4] [0] [1;2] [1;1].
Proof. exact (certify 2 17 [6;3] [false;false;true;false;true;true;true;false] 5 [0;2] [4] [0] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_139 : checkedEvent 3 17 [6;3] [false;false;true;false;false;false;false;true] 5 [3;6] [2] [0] [1;2] [0;0].
Proof. exact (certify 3 17 [6;3] [false;false;true;false;false;false;false;true] 5 [3;6] [2] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_140 : checkedEvent 4 17 [6;3] [true;true;false;true;true;true;true;false] 5 [1;4] [2] [1] [1;2] [1;1].
Proof. exact (certify 4 17 [6;3] [true;true;false;true;true;true;true;false] 5 [1;4] [2] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_141 : checkedEvent 5 17 [6;3] [true;true;false;true;false;false;false;true] 5 [5;7] [4] [1] [1;2] [0;0].
Proof. exact (certify 5 17 [6;3] [true;true;false;true;false;false;false;true] 5 [5;7] [4] [1] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_142 : checkedEvent 6 17 [6;3] [true;true;true;false;true;true;false;true] 5 [3;6] [2] [1] [1;2] [0;1].
Proof. exact (certify 6 17 [6;3] [true;true;true;false;true;true;false;true] 5 [3;6] [2] [1] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_143 : checkedEvent 7 17 [6;3] [true;false;false;false;true;false;true;true] 5 [5;7] [4] [0] [1;2] [1;0].
Proof. exact (certify 7 17 [6;3] [true;false;false;false;true;false;true;true] 5 [5;7] [4] [0] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_144 : checkedEvent 0 18 [5;0] [false;false;false;true;true;true;false;true] 5 [0;5] [2] [1] [1;2] [0;1].
Proof. exact (certify 0 18 [5;0] [false;false;false;true;true;true;false;true] 5 [0;5] [2] [1] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_145 : checkedEvent 1 18 [5;0] [false;true;true;true;true;false;true;true] 5 [1;3] [4] [1] [1;2] [1;0].
Proof. exact (certify 1 18 [5;0] [false;true;true;true;true;false;true;true] 5 [1;3] [4] [1] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_146 : checkedEvent 2 18 [5;0] [false;true;false;false;false;true;true;true] 5 [2;7] [2] [1] [1;2] [1;1].
Proof. exact (certify 2 18 [5;0] [false;true;false;false;false;true;true;true] 5 [2;7] [2] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_147 : checkedEvent 3 18 [5;0] [false;true;false;false;true;false;false;false] 5 [1;3] [4] [0] [1;2] [0;0].
Proof. exact (certify 3 18 [5;0] [false;true;false;false;true;false;false;false] 5 [1;3] [4] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_148 : checkedEvent 4 18 [5;0] [true;false;true;true;false;true;true;true] 5 [4;6] [4] [1] [1;2] [1;1].
Proof. exact (certify 4 18 [5;0] [true;false;true;true;false;true;true;true] 5 [4;6] [4] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_149 : checkedEvent 5 18 [5;0] [true;false;true;true;true;false;false;false] 5 [0;5] [2] [0] [1;2] [0;0].
Proof. exact (certify 5 18 [5;0] [true;false;true;true;true;false;false;false] 5 [0;5] [2] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_150 : checkedEvent 6 18 [5;0] [true;false;false;false;false;true;false;false] 5 [4;6] [4] [0] [1;2] [0;1].
Proof. exact (certify 6 18 [5;0] [true;false;false;false;false;true;false;false] 5 [4;6] [4] [0] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_151 : checkedEvent 7 18 [5;0] [true;true;true;false;false;false;true;false] 5 [2;7] [2] [0] [1;2] [1;0].
Proof. exact (certify 7 18 [5;0] [true;true;true;false;false;false;true;false] 5 [2;7] [2] [0] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_152 : checkedEvent 0 19 [4;1] [false;false;true;false;true;true;true;false] 5 [0;2] [4] [1] [1;2] [0;1].
Proof. exact (certify 0 19 [4;1] [false;false;true;false;true;true;true;false] 5 [0;2] [4] [1] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_153 : checkedEvent 1 19 [4;1] [false;true;false;false;true;false;false;false] 5 [1;3] [4] [1] [1;2] [1;0].
Proof. exact (certify 1 19 [4;1] [false;true;false;false;true;false;false;false] 5 [1;3] [4] [1] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_154 : checkedEvent 2 19 [4;1] [false;true;true;true;false;true;false;false] 5 [0;2] [4] [0] [1;2] [1;1].
Proof. exact (certify 2 19 [4;1] [false;true;true;true;false;true;false;false] 5 [0;2] [4] [0] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_155 : checkedEvent 3 19 [4;1] [false;true;true;true;true;false;true;true] 5 [1;3] [4] [0] [1;2] [0;0].
Proof. exact (certify 3 19 [4;1] [false;true;true;true;true;false;true;true] 5 [1;3] [4] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_156 : checkedEvent 4 19 [4;1] [true;false;false;false;false;true;false;false] 5 [4;6] [4] [1] [1;2] [1;1].
Proof. exact (certify 4 19 [4;1] [true;false;false;false;false;true;false;false] 5 [4;6] [4] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_157 : checkedEvent 5 19 [4;1] [true;false;false;false;true;false;true;true] 5 [5;7] [4] [1] [1;2] [0;0].
Proof. exact (certify 5 19 [4;1] [true;false;false;false;true;false;true;true] 5 [5;7] [4] [1] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_158 : checkedEvent 6 19 [4;1] [true;false;true;true;false;true;true;true] 5 [4;6] [4] [0] [1;2] [0;1].
Proof. exact (certify 6 19 [4;1] [true;false;true;true;false;true;true;true] 5 [4;6] [4] [0] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_159 : checkedEvent 7 19 [4;1] [true;true;false;true;false;false;false;true] 5 [5;7] [4] [0] [1;2] [1;0].
Proof. exact (certify 7 19 [4;1] [true;true;false;true;false;false;false;true] 5 [5;7] [4] [0] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_160 : checkedEvent 0 20 [7;1] [true;false;true;true;true;true;true;false] 6 [0;4] [1] [0] [1;2] [0;1].
Proof. exact (certify 0 20 [7;1] [true;false;true;true;true;true;true;false] 6 [0;4] [1] [0] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_161 : checkedEvent 1 20 [7;1] [true;true;false;true;true;false;false;false] 6 [1;5] [1] [1] [1;2] [1;0].
Proof. exact (certify 1 20 [7;1] [true;true;false;true;true;false;false;false] 6 [1;5] [1] [1] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_162 : checkedEvent 2 20 [7;1] [true;true;true;false;false;true;false;false] 6 [2;6] [1] [1] [1;2] [1;1].
Proof. exact (certify 2 20 [7;1] [true;true;true;false;false;true;false;false] 6 [2;6] [1] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_163 : checkedEvent 3 20 [7;1] [true;true;true;false;true;false;true;true] 6 [3;7] [1] [0] [1;2] [0;0].
Proof. exact (certify 3 20 [7;1] [true;true;true;false;true;false;true;true] 6 [3;7] [1] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_164 : checkedEvent 4 20 [7;1] [false;false;false;true;false;true;false;false] 6 [0;4] [1] [1] [1;2] [1;1].
Proof. exact (certify 4 20 [7;1] [false;false;false;true;false;true;false;false] 6 [0;4] [1] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_165 : checkedEvent 5 20 [7;1] [false;false;false;true;true;false;true;true] 6 [1;5] [1] [0] [1;2] [0;0].
Proof. exact (certify 5 20 [7;1] [false;false;false;true;true;false;true;true] 6 [1;5] [1] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_166 : checkedEvent 6 20 [7;1] [false;false;true;false;false;true;true;true] 6 [2;6] [1] [0] [1;2] [0;1].
Proof. exact (certify 6 20 [7;1] [false;false;true;false;false;true;true;true] 6 [2;6] [1] [0] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_167 : checkedEvent 7 20 [7;1] [false;true;false;false;false;false;false;true] 6 [3;7] [1] [1] [1;2] [1;0].
Proof. exact (certify 7 20 [7;1] [false;true;false;false;false;false;false;true] 6 [3;7] [1] [1] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_168 : checkedEvent 0 21 [6;0] [false;true;true;true;true;true;false;true] 6 [0;3] [2] [1] [1;2] [0;1].
Proof. exact (certify 0 21 [6;0] [false;true;true;true;true;true;false;true] 6 [0;3] [2] [1] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_169 : checkedEvent 1 21 [6;0] [false;false;false;true;true;false;true;true] 6 [1;5] [1] [1] [1;2] [1;0].
Proof. exact (certify 1 21 [6;0] [false;false;false;true;true;false;true;true] 6 [1;5] [1] [1] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_170 : checkedEvent 2 21 [6;0] [false;false;true;false;false;true;true;true] 6 [2;6] [1] [1] [1;2] [1;1].
Proof. exact (certify 2 21 [6;0] [false;false;true;false;false;true;true;true] 6 [2;6] [1] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_171 : checkedEvent 3 21 [6;0] [false;false;true;false;true;false;false;false] 6 [0;3] [2] [0] [1;2] [0;0].
Proof. exact (certify 3 21 [6;0] [false;false;true;false;true;false;false;false] 6 [0;3] [2] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_172 : checkedEvent 4 21 [6;0] [true;true;false;true;false;true;true;true] 6 [4;7] [2] [1] [1;2] [1;1].
Proof. exact (certify 4 21 [6;0] [true;true;false;true;false;true;true;true] 6 [4;7] [2] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_173 : checkedEvent 5 21 [6;0] [true;true;false;true;true;false;false;false] 6 [1;5] [1] [0] [1;2] [0;0].
Proof. exact (certify 5 21 [6;0] [true;true;false;true;true;false;false;false] 6 [1;5] [1] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_174 : checkedEvent 6 21 [6;0] [true;true;true;false;false;true;false;false] 6 [2;6] [1] [0] [1;2] [0;1].
Proof. exact (certify 6 21 [6;0] [true;true;true;false;false;true;false;false] 6 [2;6] [1] [0] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_175 : checkedEvent 7 21 [6;0] [true;false;false;false;false;false;true;false] 6 [4;7] [2] [0] [1;2] [1;0].
Proof. exact (certify 7 21 [6;0] [true;false;false;false;false;false;true;false] 6 [4;7] [2] [0] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_176 : checkedEvent 0 22 [5;3] [false;false;false;true;false;true;false;false] 6 [0;4] [1] [0] [1;2] [0;1].
Proof. exact (certify 0 22 [5;3] [false;false;false;true;false;true;false;false] 6 [0;4] [1] [0] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_177 : checkedEvent 1 22 [5;3] [false;true;true;true;false;false;true;false] 6 [1;2] [2] [0] [1;2] [1;0].
Proof. exact (certify 1 22 [5;3] [false;true;true;true;false;false;true;false] 6 [1;2] [2] [0] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_178 : checkedEvent 2 22 [5;3] [false;true;false;false;true;true;true;false] 6 [1;2] [2] [1] [1;2] [1;1].
Proof. exact (certify 2 22 [5;3] [false;true;false;false;true;true;true;false] 6 [1;2] [2] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_179 : checkedEvent 3 22 [5;3] [false;true;false;false;false;false;false;true] 6 [3;7] [1] [0] [1;2] [0;0].
Proof. exact (certify 3 22 [5;3] [false;true;false;false;false;false;false;true] 6 [3;7] [1] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_180 : checkedEvent 4 22 [5;3] [true;false;true;true;true;true;true;false] 6 [0;4] [1] [1] [1;2] [1;1].
Proof. exact (certify 4 22 [5;3] [true;false;true;true;true;true;true;false] 6 [0;4] [1] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_181 : checkedEvent 5 22 [5;3] [true;false;true;true;false;false;false;true] 6 [5;6] [2] [0] [1;2] [0;0].
Proof. exact (certify 5 22 [5;3] [true;false;true;true;false;false;false;true] 6 [5;6] [2] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_182 : checkedEvent 6 22 [5;3] [true;false;false;false;true;true;false;true] 6 [5;6] [2] [1] [1;2] [0;1].
Proof. exact (certify 6 22 [5;3] [true;false;false;false;true;true;false;true] 6 [5;6] [2] [1] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_183 : checkedEvent 7 22 [5;3] [true;true;true;false;true;false;true;true] 6 [3;7] [1] [1] [1;2] [1;0].
Proof. exact (certify 7 22 [5;3] [true;true;true;false;true;false;true;true] 6 [3;7] [1] [1] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_184 : checkedEvent 0 23 [4;2] [false;false;true;false;true;false;false;false] 6 [0;3] [2] [1] [1;2] [0;1].
Proof. exact (certify 0 23 [4;2] [false;false;true;false;true;false;false;false] 6 [0;3] [2] [1] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_185 : checkedEvent 1 23 [4;2] [false;true;false;false;true;true;true;false] 6 [1;2] [2] [0] [1;2] [1;0].
Proof. exact (certify 1 23 [4;2] [false;true;false;false;true;true;true;false] 6 [1;2] [2] [0] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_186 : checkedEvent 2 23 [4;2] [false;true;true;true;false;false;true;false] 6 [1;2] [2] [1] [1;2] [1;1].
Proof. exact (certify 2 23 [4;2] [false;true;true;true;false;false;true;false] 6 [1;2] [2] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_187 : checkedEvent 3 23 [4;2] [false;true;true;true;true;true;false;true] 6 [0;3] [2] [0] [1;2] [0;0].
Proof. exact (certify 3 23 [4;2] [false;true;true;true;true;true;false;true] 6 [0;3] [2] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_188 : checkedEvent 4 23 [4;2] [true;false;false;false;false;false;true;false] 6 [4;7] [2] [1] [1;2] [1;1].
Proof. exact (certify 4 23 [4;2] [true;false;false;false;false;false;true;false] 6 [4;7] [2] [1] [1;2] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_189 : checkedEvent 5 23 [4;2] [true;false;false;false;true;true;false;true] 6 [5;6] [2] [0] [1;2] [0;0].
Proof. exact (certify 5 23 [4;2] [true;false;false;false;true;true;false;true] 6 [5;6] [2] [0] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_190 : checkedEvent 6 23 [4;2] [true;false;true;true;false;false;false;true] 6 [5;6] [2] [1] [1;2] [0;1].
Proof. exact (certify 6 23 [4;2] [true;false;true;true;false;false;false;true] 6 [5;6] [2] [1] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_191 : checkedEvent 7 23 [4;2] [true;true;false;true;false;true;true;true] 6 [4;7] [2] [0] [1;2] [1;0].
Proof. exact (certify 7 23 [4;2] [true;true;false;true;false;true;true;true] 6 [4;7] [2] [0] [1;2] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_192 : checkedEvent 0 24 [7;0] [true;false;true;true;true;true;false;true] 7 [0;5;6] [4;7] [1;0] [1;2;4] [0;1;1].
Proof. exact (certify 0 24 [7;0] [true;false;true;true;true;true;false;true] 7 [0;5;6] [4;7] [1;0] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_193 : checkedEvent 1 24 [7;0] [true;true;false;true;true;false;true;true] 7 [1;5;7] [4;7] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 24 [7;0] [true;true;false;true;true;false;true;true] 7 [1;5;7] [4;7] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_194 : checkedEvent 2 24 [7;0] [true;true;true;false;false;true;true;true] 7 [2;6;7] [1;2] [1;1] [1;2;4] [1;1;0].
Proof. exact (certify 2 24 [7;0] [true;true;true;false;false;true;true;true] 7 [2;6;7] [1;2] [1;1] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_195 : checkedEvent 3 24 [7;0] [true;true;true;false;true;false;false;false] 7 [3] [] [] [1;2;4] [0;0;0].
Proof. exact (certify 3 24 [7;0] [true;true;true;false;true;false;false;false] 7 [3] [] [] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_196 : checkedEvent 4 24 [7;0] [false;false;false;true;false;true;true;true] 7 [4] [] [] [1;2;4] [1;1;1].
Proof. exact (certify 4 24 [7;0] [false;false;false;true;false;true;true;true] 7 [4] [] [] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_197 : checkedEvent 5 24 [7;0] [false;false;false;true;true;false;false;false] 7 [0;1;5] [1;2] [0;0] [1;2;4] [0;0;1].
Proof. exact (certify 5 24 [7;0] [false;false;false;true;true;false;false;false] 7 [0;1;5] [1;2] [0;0] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_198 : checkedEvent 6 24 [7;0] [false;false;true;false;false;true;false;false] 7 [0;2;6] [4;7] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 24 [7;0] [false;false;true;false;false;true;false;false] 7 [0;2;6] [4;7] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_199 : checkedEvent 7 24 [7;0] [false;true;false;false;false;false;true;false] 7 [1;2;7] [4;7] [0;1] [1;2;4] [1;0;0].
Proof. exact (certify 7 24 [7;0] [false;true;false;false;false;false;true;false] 7 [1;2;7] [4;7] [0;1] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_200 : checkedEvent 0 25 [6;1] [false;true;true;true;true;true;true;false] 7 [0;1;2] [1;2] [0;1] [1;2;4] [0;1;1].
Proof. exact (certify 0 25 [6;1] [false;true;true;true;true;true;true;false] 7 [0;1;2] [1;2] [0;1] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_201 : checkedEvent 1 25 [6;1] [false;false;false;true;true;false;false;false] 7 [0;1;5] [1;2] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 25 [6;1] [false;false;false;true;true;false;false;false] 7 [0;1;5] [1;2] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_202 : checkedEvent 2 25 [6;1] [false;false;true;false;false;true;false;false] 7 [0;2;6] [4;7] [0;0] [1;2;4] [1;1;0].
Proof. exact (certify 2 25 [6;1] [false;false;true;false;false;true;false;false] 7 [0;2;6] [4;7] [0;0] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_203 : checkedEvent 3 25 [6;1] [false;false;true;false;true;false;true;true] 7 [3] [] [] [1;2;4] [0;0;0].
Proof. exact (certify 3 25 [6;1] [false;false;true;false;true;false;true;true] 7 [3] [] [] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_204 : checkedEvent 4 25 [6;1] [true;true;false;true;false;true;false;false] 7 [4] [] [] [1;2;4] [1;1;1].
Proof. exact (certify 4 25 [6;1] [true;true;false;true;false;true;false;false] 7 [4] [] [] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_205 : checkedEvent 5 25 [6;1] [true;true;false;true;true;false;true;true] 7 [1;5;7] [4;7] [1;1] [1;2;4] [0;0;1].
Proof. exact (certify 5 25 [6;1] [true;true;false;true;true;false;true;true] 7 [1;5;7] [4;7] [1;1] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_206 : checkedEvent 6 25 [6;1] [true;true;true;false;false;true;true;true] 7 [2;6;7] [1;2] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 25 [6;1] [true;true;true;false;false;true;true;true] 7 [2;6;7] [1;2] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_207 : checkedEvent 7 25 [6;1] [true;false;false;false;false;false;false;true] 7 [5;6;7] [1;2] [1;0] [1;2;4] [1;0;0].
Proof. exact (certify 7 25 [6;1] [true;false;false;false;false;false;false;true] 7 [5;6;7] [1;2] [1;0] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_208 : checkedEvent 0 26 [5;2] [false;false;false;true;true;false;false;false] 7 [0;1;5] [1;2] [0;1] [1;2;4] [0;1;1].
Proof. exact (certify 0 26 [5;2] [false;false;false;true;true;false;false;false] 7 [0;1;5] [1;2] [0;1] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_209 : checkedEvent 1 26 [5;2] [false;true;true;true;true;true;true;false] 7 [0;1;2] [1;2] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 26 [5;2] [false;true;true;true;true;true;true;false] 7 [0;1;2] [1;2] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_210 : checkedEvent 2 26 [5;2] [false;true;false;false;false;false;true;false] 7 [1;2;7] [4;7] [0;0] [1;2;4] [1;1;0].
Proof. exact (certify 2 26 [5;2] [false;true;false;false;false;false;true;false] 7 [1;2;7] [4;7] [0;0] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_211 : checkedEvent 3 26 [5;2] [false;true;false;false;true;true;false;true] 7 [3] [] [] [1;2;4] [0;0;0].
Proof. exact (certify 3 26 [5;2] [false;true;false;false;true;true;false;true] 7 [3] [] [] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_212 : checkedEvent 4 26 [5;2] [true;false;true;true;false;false;true;false] 7 [4] [] [] [1;2;4] [1;1;1].
Proof. exact (certify 4 26 [5;2] [true;false;true;true;false;false;true;false] 7 [4] [] [] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_213 : checkedEvent 5 26 [5;2] [true;false;true;true;true;true;false;true] 7 [0;5;6] [4;7] [1;1] [1;2;4] [0;0;1].
Proof. exact (certify 5 26 [5;2] [true;false;true;true;true;true;false;true] 7 [0;5;6] [4;7] [1;1] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_214 : checkedEvent 6 26 [5;2] [true;false;false;false;false;false;false;true] 7 [5;6;7] [1;2] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 26 [5;2] [true;false;false;false;false;false;false;true] 7 [5;6;7] [1;2] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_215 : checkedEvent 7 26 [5;2] [true;true;true;false;false;true;true;true] 7 [2;6;7] [1;2] [1;0] [1;2;4] [1;0;0].
Proof. exact (certify 7 26 [5;2] [true;true;true;false;false;true;true;true] 7 [2;6;7] [1;2] [1;0] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_216 : checkedEvent 0 27 [4;3] [false;false;true;false;false;true;false;false] 7 [0;2;6] [4;7] [1;0] [1;2;4] [0;1;1].
Proof. exact (certify 0 27 [4;3] [false;false;true;false;false;true;false;false] 7 [0;2;6] [4;7] [1;0] [1;2;4] [0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_217 : checkedEvent 1 27 [4;3] [false;true;false;false;false;false;true;false] 7 [1;2;7] [4;7] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 27 [4;3] [false;true;false;false;false;false;true;false] 7 [1;2;7] [4;7] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_218 : checkedEvent 2 27 [4;3] [false;true;true;true;true;true;true;false] 7 [0;1;2] [1;2] [1;1] [1;2;4] [1;1;0].
Proof. exact (certify 2 27 [4;3] [false;true;true;true;true;true;true;false] 7 [0;1;2] [1;2] [1;1] [1;2;4] [1;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_219 : checkedEvent 3 27 [4;3] [false;true;true;true;false;false;false;true] 7 [3] [] [] [1;2;4] [0;0;0].
Proof. exact (certify 3 27 [4;3] [false;true;true;true;false;false;false;true] 7 [3] [] [] [1;2;4] [0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_220 : checkedEvent 4 27 [4;3] [true;false;false;false;true;true;true;false] 7 [4] [] [] [1;2;4] [1;1;1].
Proof. exact (certify 4 27 [4;3] [true;false;false;false;true;true;true;false] 7 [4] [] [] [1;2;4] [1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_221 : checkedEvent 5 27 [4;3] [true;false;false;false;false;false;false;true] 7 [5;6;7] [1;2] [0;0] [1;2;4] [0;0;1].
Proof. exact (certify 5 27 [4;3] [true;false;false;false;false;false;false;true] 7 [5;6;7] [1;2] [0;0] [1;2;4] [0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_222 : checkedEvent 6 27 [4;3] [true;false;true;true;true;true;false;true] 7 [0;5;6] [4;7] [0;1] [1;2;4] [0;1;0].
Proof. exact (certify 6 27 [4;3] [true;false;true;true;true;true;false;true] 7 [0;5;6] [4;7] [0;1] [1;2;4] [0;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_223 : checkedEvent 7 27 [4;3] [true;true;false;true;true;false;true;true] 7 [1;5;7] [4;7] [0;1] [1;2;4] [1;0;0].
Proof. exact (certify 7 27 [4;3] [true;true;false;true;true;false;true;true] 7 [1;5;7] [4;7] [0;1] [1;2;4] [1;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
