From Stdlib Require Import Arith Bool List.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall FragilePositions ThirtyEight NinePlaces.

Definition putFirst (w:Bits) := atB w 7 :: firstn 7 w.
Definition confirm (i:nat) (r:Row) := map (fun j=>Digit (Rate i j)) r.
Definition checkedEvent (f:Desk) (i e:nat) (p:Row) (wire:Bits) (t:nat) (u b c:Row) :=
  i<8 /\ e<28 /\ BadPositions e=p /\ length wire=8 /\
  Delivered i e=putFirst wire /\ Extra zero e=t /\ Origins (putFirst wire)=u /\
  f (putFirst wire)=b /\ confirm i b=c /\ CanAsk u b /\ Capped f.

Lemma certify (f:Desk) (i e:nat) (p:Row) (wire:Bits) (t:nat) (u b c:Row)
    (si:(i<?8)=true) (se:(e<?28)=true) (pp:BadPositions e=p)
    (k:length wire=8) (x:Delivered i e=putFirst wire)
    (l:Extra zero e=t) (m:Origins (putFirst wire)=u)
    (q:f (putFirst wire)=b) (r:confirm i b=c) (h:Capped f) :
    checkedEvent f i e p wire t u b c.
Proof.
  apply Nat.ltb_lt in si,se.
  assert (valid:CanAsk u b) by
    (rewrite <-m,<-q,<-x;exact (proj2 ((proj1 (proj1 h)) i e si se))).
  exact (conj si (conj se (conj pp (conj k (conj x (conj l (conj m
    (conj q (conj r (conj valid h)))))))))).
Qed.

Theorem cappedExample (a b:nat) (ha:UnitSlot a) (hb:UnitSlot b) :
    Capped (Nine a b).
Proof. exact (proj1 (proj1 (attain_law a b ha hb))). Qed.
Theorem case_0 : checkedEvent (Nine 1 1) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [].
Proof. exact (certify (Nine 1 1) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_1 : checkedEvent (Nine 1 1) 0 1 [5;4] [false;false;false;false;true;true;false;false] 1 [0] [2;7] [1;0].
Proof. exact (certify (Nine 1 1) 0 1 [5;4] [false;false;false;false;true;true;false;false] 1 [0] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_2 : checkedEvent (Nine 1 1) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0].
Proof. exact (certify (Nine 1 1) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_3 : checkedEvent (Nine 1 1) 1 5 [6;4] [false;false;false;false;true;false;true;false] 1 [1] [] [].
Proof. exact (certify (Nine 1 1) 1 5 [6;4] [false;false;false;false;true;false;true;false] 1 [1] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_4 : checkedEvent (Nine 1 1) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0].
Proof. exact (certify (Nine 1 1) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_5 : checkedEvent (Nine 1 1) 2 13 [6;2] [false;false;true;false;false;false;true;false] 1 [2] [] [].
Proof. exact (certify (Nine 1 1) 2 13 [6;2] [false;false;true;false;false;false;true;false] 1 [2] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_6 : checkedEvent (Nine 1 1) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0].
Proof. exact (certify (Nine 1 1) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_7 : checkedEvent (Nine 1 1) 3 25 [6;1] [false;false;true;false;true;false;true;true] 1 [3] [] [].
Proof. exact (certify (Nine 1 1) 3 25 [6;1] [false;false;true;false;true;false;true;true] 1 [3] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_8 : checkedEvent (Nine 1 1) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1].
Proof. exact (certify (Nine 1 1) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_9 : checkedEvent (Nine 1 1) 4 25 [6;1] [true;true;false;true;false;true;false;false] 1 [4] [] [].
Proof. exact (certify (Nine 1 1) 4 25 [6;1] [true;true;false;true;false;true;false;false] 1 [4] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_10 : checkedEvent (Nine 1 1) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1].
Proof. exact (certify (Nine 1 1) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_11 : checkedEvent (Nine 1 1) 5 13 [6;2] [true;true;false;true;true;true;false;true] 1 [5] [] [].
Proof. exact (certify (Nine 1 1) 5 13 [6;2] [true;true;false;true;true;true;false;true] 1 [5] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_12 : checkedEvent (Nine 1 1) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1].
Proof. exact (certify (Nine 1 1) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_13 : checkedEvent (Nine 1 1) 6 5 [6;4] [true;true;true;true;false;true;false;true] 1 [6] [] [].
Proof. exact (certify (Nine 1 1) 6 5 [6;4] [true;true;true;true;false;true;false;true] 1 [6] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_14 : checkedEvent (Nine 1 1) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [].
Proof. exact (certify (Nine 1 1) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_15 : checkedEvent (Nine 1 1) 7 1 [5;4] [true;true;true;true;false;false;true;true] 1 [7] [2;7] [0;1].
Proof. exact (certify (Nine 1 1) 7 1 [5;4] [true;true;true;true;false;false;true;true] 1 [7] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_16 : checkedEvent (Nine 1 2) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [].
Proof. exact (certify (Nine 1 2) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_17 : checkedEvent (Nine 1 2) 0 1 [5;4] [false;false;false;false;true;true;false;false] 1 [0] [2;7] [1;0].
Proof. exact (certify (Nine 1 2) 0 1 [5;4] [false;false;false;false;true;true;false;false] 1 [0] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_18 : checkedEvent (Nine 1 2) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0].
Proof. exact (certify (Nine 1 2) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_19 : checkedEvent (Nine 1 2) 1 6 [3;1] [false;true;false;true;false;false;false;false] 1 [1] [] [].
Proof. exact (certify (Nine 1 2) 1 6 [3;1] [false;true;false;true;false;false;false;false] 1 [1] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_20 : checkedEvent (Nine 1 2) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0].
Proof. exact (certify (Nine 1 2) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_21 : checkedEvent (Nine 1 2) 2 14 [5;1] [false;true;false;false;false;true;false;false] 1 [2] [] [].
Proof. exact (certify (Nine 1 2) 2 14 [5;1] [false;true;false;false;false;true;false;false] 1 [2] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_22 : checkedEvent (Nine 1 2) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0].
Proof. exact (certify (Nine 1 2) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_23 : checkedEvent (Nine 1 2) 3 26 [5;2] [false;true;false;false;true;true;false;true] 1 [3] [] [].
Proof. exact (certify (Nine 1 2) 3 26 [5;2] [false;true;false;false;true;true;false;true] 1 [3] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_24 : checkedEvent (Nine 1 2) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1].
Proof. exact (certify (Nine 1 2) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_25 : checkedEvent (Nine 1 2) 4 26 [5;2] [true;false;true;true;false;false;true;false] 1 [4] [] [].
Proof. exact (certify (Nine 1 2) 4 26 [5;2] [true;false;true;true;false;false;true;false] 1 [4] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_26 : checkedEvent (Nine 1 2) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1].
Proof. exact (certify (Nine 1 2) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_27 : checkedEvent (Nine 1 2) 5 14 [5;1] [true;false;true;true;true;false;true;true] 1 [5] [] [].
Proof. exact (certify (Nine 1 2) 5 14 [5;1] [true;false;true;true;true;false;true;true] 1 [5] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_28 : checkedEvent (Nine 1 2) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1].
Proof. exact (certify (Nine 1 2) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_29 : checkedEvent (Nine 1 2) 6 6 [3;1] [true;false;true;false;true;true;true;true] 1 [6] [] [].
Proof. exact (certify (Nine 1 2) 6 6 [3;1] [true;false;true;false;true;true;true;true] 1 [6] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_30 : checkedEvent (Nine 1 2) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [].
Proof. exact (certify (Nine 1 2) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_31 : checkedEvent (Nine 1 2) 7 2 [3;2] [true;true;false;false;true;true;true;true] 1 [7] [2;7] [0;1].
Proof. exact (certify (Nine 1 2) 7 2 [3;2] [true;true;false;false;true;true;true;true] 1 [7] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_32 : checkedEvent (Nine 1 3) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [].
Proof. exact (certify (Nine 1 3) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_33 : checkedEvent (Nine 1 3) 0 1 [5;4] [false;false;false;false;true;true;false;false] 1 [0] [2;7] [1;0].
Proof. exact (certify (Nine 1 3) 0 1 [5;4] [false;false;false;false;true;true;false;false] 1 [0] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_34 : checkedEvent (Nine 1 3) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0].
Proof. exact (certify (Nine 1 3) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_35 : checkedEvent (Nine 1 3) 1 7 [2;0] [false;true;false;true;true;true;true;true] 1 [1] [] [].
Proof. exact (certify (Nine 1 3) 1 7 [2;0] [false;true;false;true;true;true;true;true] 1 [1] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_36 : checkedEvent (Nine 1 3) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0].
Proof. exact (certify (Nine 1 3) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_37 : checkedEvent (Nine 1 3) 2 15 [4;0] [false;true;true;true;false;true;true;true] 1 [2] [] [].
Proof. exact (certify (Nine 1 3) 2 15 [4;0] [false;true;true;true;false;true;true;true] 1 [2] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_38 : checkedEvent (Nine 1 3) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0].
Proof. exact (certify (Nine 1 3) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_39 : checkedEvent (Nine 1 3) 3 27 [4;3] [false;true;true;true;false;false;false;true] 1 [3] [] [].
Proof. exact (certify (Nine 1 3) 3 27 [4;3] [false;true;true;true;false;false;false;true] 1 [3] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_40 : checkedEvent (Nine 1 3) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1].
Proof. exact (certify (Nine 1 3) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_41 : checkedEvent (Nine 1 3) 4 27 [4;3] [true;false;false;false;true;true;true;false] 1 [4] [] [].
Proof. exact (certify (Nine 1 3) 4 27 [4;3] [true;false;false;false;true;true;true;false] 1 [4] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_42 : checkedEvent (Nine 1 3) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1].
Proof. exact (certify (Nine 1 3) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_43 : checkedEvent (Nine 1 3) 5 15 [4;0] [true;false;false;false;true;false;false;false] 1 [5] [] [].
Proof. exact (certify (Nine 1 3) 5 15 [4;0] [true;false;false;false;true;false;false;false] 1 [5] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_44 : checkedEvent (Nine 1 3) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1].
Proof. exact (certify (Nine 1 3) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_45 : checkedEvent (Nine 1 3) 6 7 [2;0] [true;false;true;false;false;false;false;false] 1 [6] [] [].
Proof. exact (certify (Nine 1 3) 6 7 [2;0] [true;false;true;false;false;false;false;false] 1 [6] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_46 : checkedEvent (Nine 1 3) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [].
Proof. exact (certify (Nine 1 3) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_47 : checkedEvent (Nine 1 3) 7 3 [1;0] [true;true;false;false;false;false;false;false] 1 [7] [2;7] [0;1].
Proof. exact (certify (Nine 1 3) 7 3 [1;0] [true;true;false;false;false;false;false;false] 1 [7] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_48 : checkedEvent (Nine 2 1) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [].
Proof. exact (certify (Nine 2 1) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_49 : checkedEvent (Nine 2 1) 0 2 [3;2] [false;false;true;true;false;false;false;false] 1 [0] [2;7] [1;0].
Proof. exact (certify (Nine 2 1) 0 2 [3;2] [false;false;true;true;false;false;false;false] 1 [0] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_50 : checkedEvent (Nine 2 1) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0].
Proof. exact (certify (Nine 2 1) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_51 : checkedEvent (Nine 2 1) 1 5 [6;4] [false;false;false;false;true;false;true;false] 1 [1] [] [].
Proof. exact (certify (Nine 2 1) 1 5 [6;4] [false;false;false;false;true;false;true;false] 1 [1] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_52 : checkedEvent (Nine 2 1) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0].
Proof. exact (certify (Nine 2 1) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_53 : checkedEvent (Nine 2 1) 2 13 [6;2] [false;false;true;false;false;false;true;false] 1 [2] [] [].
Proof. exact (certify (Nine 2 1) 2 13 [6;2] [false;false;true;false;false;false;true;false] 1 [2] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_54 : checkedEvent (Nine 2 1) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0].
Proof. exact (certify (Nine 2 1) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_55 : checkedEvent (Nine 2 1) 3 25 [6;1] [false;false;true;false;true;false;true;true] 1 [3] [] [].
Proof. exact (certify (Nine 2 1) 3 25 [6;1] [false;false;true;false;true;false;true;true] 1 [3] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_56 : checkedEvent (Nine 2 1) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1].
Proof. exact (certify (Nine 2 1) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_57 : checkedEvent (Nine 2 1) 4 25 [6;1] [true;true;false;true;false;true;false;false] 1 [4] [] [].
Proof. exact (certify (Nine 2 1) 4 25 [6;1] [true;true;false;true;false;true;false;false] 1 [4] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_58 : checkedEvent (Nine 2 1) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1].
Proof. exact (certify (Nine 2 1) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_59 : checkedEvent (Nine 2 1) 5 13 [6;2] [true;true;false;true;true;true;false;true] 1 [5] [] [].
Proof. exact (certify (Nine 2 1) 5 13 [6;2] [true;true;false;true;true;true;false;true] 1 [5] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_60 : checkedEvent (Nine 2 1) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1].
Proof. exact (certify (Nine 2 1) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_61 : checkedEvent (Nine 2 1) 6 5 [6;4] [true;true;true;true;false;true;false;true] 1 [6] [] [].
Proof. exact (certify (Nine 2 1) 6 5 [6;4] [true;true;true;true;false;true;false;true] 1 [6] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_62 : checkedEvent (Nine 2 1) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [].
Proof. exact (certify (Nine 2 1) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_63 : checkedEvent (Nine 2 1) 7 1 [5;4] [true;true;true;true;false;false;true;true] 1 [7] [2;7] [0;1].
Proof. exact (certify (Nine 2 1) 7 1 [5;4] [true;true;true;true;false;false;true;true] 1 [7] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_64 : checkedEvent (Nine 2 2) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [].
Proof. exact (certify (Nine 2 2) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_65 : checkedEvent (Nine 2 2) 0 2 [3;2] [false;false;true;true;false;false;false;false] 1 [0] [2;7] [1;0].
Proof. exact (certify (Nine 2 2) 0 2 [3;2] [false;false;true;true;false;false;false;false] 1 [0] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_66 : checkedEvent (Nine 2 2) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0].
Proof. exact (certify (Nine 2 2) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_67 : checkedEvent (Nine 2 2) 1 6 [3;1] [false;true;false;true;false;false;false;false] 1 [1] [] [].
Proof. exact (certify (Nine 2 2) 1 6 [3;1] [false;true;false;true;false;false;false;false] 1 [1] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_68 : checkedEvent (Nine 2 2) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0].
Proof. exact (certify (Nine 2 2) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_69 : checkedEvent (Nine 2 2) 2 14 [5;1] [false;true;false;false;false;true;false;false] 1 [2] [] [].
Proof. exact (certify (Nine 2 2) 2 14 [5;1] [false;true;false;false;false;true;false;false] 1 [2] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_70 : checkedEvent (Nine 2 2) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0].
Proof. exact (certify (Nine 2 2) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_71 : checkedEvent (Nine 2 2) 3 26 [5;2] [false;true;false;false;true;true;false;true] 1 [3] [] [].
Proof. exact (certify (Nine 2 2) 3 26 [5;2] [false;true;false;false;true;true;false;true] 1 [3] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_72 : checkedEvent (Nine 2 2) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1].
Proof. exact (certify (Nine 2 2) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_73 : checkedEvent (Nine 2 2) 4 26 [5;2] [true;false;true;true;false;false;true;false] 1 [4] [] [].
Proof. exact (certify (Nine 2 2) 4 26 [5;2] [true;false;true;true;false;false;true;false] 1 [4] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_74 : checkedEvent (Nine 2 2) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1].
Proof. exact (certify (Nine 2 2) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_75 : checkedEvent (Nine 2 2) 5 14 [5;1] [true;false;true;true;true;false;true;true] 1 [5] [] [].
Proof. exact (certify (Nine 2 2) 5 14 [5;1] [true;false;true;true;true;false;true;true] 1 [5] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_76 : checkedEvent (Nine 2 2) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1].
Proof. exact (certify (Nine 2 2) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_77 : checkedEvent (Nine 2 2) 6 6 [3;1] [true;false;true;false;true;true;true;true] 1 [6] [] [].
Proof. exact (certify (Nine 2 2) 6 6 [3;1] [true;false;true;false;true;true;true;true] 1 [6] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_78 : checkedEvent (Nine 2 2) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [].
Proof. exact (certify (Nine 2 2) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_79 : checkedEvent (Nine 2 2) 7 2 [3;2] [true;true;false;false;true;true;true;true] 1 [7] [2;7] [0;1].
Proof. exact (certify (Nine 2 2) 7 2 [3;2] [true;true;false;false;true;true;true;true] 1 [7] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_80 : checkedEvent (Nine 2 3) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [].
Proof. exact (certify (Nine 2 3) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_81 : checkedEvent (Nine 2 3) 0 2 [3;2] [false;false;true;true;false;false;false;false] 1 [0] [2;7] [1;0].
Proof. exact (certify (Nine 2 3) 0 2 [3;2] [false;false;true;true;false;false;false;false] 1 [0] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_82 : checkedEvent (Nine 2 3) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0].
Proof. exact (certify (Nine 2 3) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_83 : checkedEvent (Nine 2 3) 1 7 [2;0] [false;true;false;true;true;true;true;true] 1 [1] [] [].
Proof. exact (certify (Nine 2 3) 1 7 [2;0] [false;true;false;true;true;true;true;true] 1 [1] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_84 : checkedEvent (Nine 2 3) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0].
Proof. exact (certify (Nine 2 3) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_85 : checkedEvent (Nine 2 3) 2 15 [4;0] [false;true;true;true;false;true;true;true] 1 [2] [] [].
Proof. exact (certify (Nine 2 3) 2 15 [4;0] [false;true;true;true;false;true;true;true] 1 [2] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_86 : checkedEvent (Nine 2 3) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0].
Proof. exact (certify (Nine 2 3) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_87 : checkedEvent (Nine 2 3) 3 27 [4;3] [false;true;true;true;false;false;false;true] 1 [3] [] [].
Proof. exact (certify (Nine 2 3) 3 27 [4;3] [false;true;true;true;false;false;false;true] 1 [3] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_88 : checkedEvent (Nine 2 3) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1].
Proof. exact (certify (Nine 2 3) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_89 : checkedEvent (Nine 2 3) 4 27 [4;3] [true;false;false;false;true;true;true;false] 1 [4] [] [].
Proof. exact (certify (Nine 2 3) 4 27 [4;3] [true;false;false;false;true;true;true;false] 1 [4] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_90 : checkedEvent (Nine 2 3) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1].
Proof. exact (certify (Nine 2 3) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_91 : checkedEvent (Nine 2 3) 5 15 [4;0] [true;false;false;false;true;false;false;false] 1 [5] [] [].
Proof. exact (certify (Nine 2 3) 5 15 [4;0] [true;false;false;false;true;false;false;false] 1 [5] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_92 : checkedEvent (Nine 2 3) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1].
Proof. exact (certify (Nine 2 3) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_93 : checkedEvent (Nine 2 3) 6 7 [2;0] [true;false;true;false;false;false;false;false] 1 [6] [] [].
Proof. exact (certify (Nine 2 3) 6 7 [2;0] [true;false;true;false;false;false;false;false] 1 [6] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_94 : checkedEvent (Nine 2 3) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [].
Proof. exact (certify (Nine 2 3) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_95 : checkedEvent (Nine 2 3) 7 3 [1;0] [true;true;false;false;false;false;false;false] 1 [7] [2;7] [0;1].
Proof. exact (certify (Nine 2 3) 7 3 [1;0] [true;true;false;false;false;false;false;false] 1 [7] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 2 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_96 : checkedEvent (Nine 3 1) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [].
Proof. exact (certify (Nine 3 1) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_97 : checkedEvent (Nine 3 1) 0 3 [1;0] [false;false;true;true;true;true;true;true] 1 [0] [2;7] [1;0].
Proof. exact (certify (Nine 3 1) 0 3 [1;0] [false;false;true;true;true;true;true;true] 1 [0] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_98 : checkedEvent (Nine 3 1) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0].
Proof. exact (certify (Nine 3 1) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_99 : checkedEvent (Nine 3 1) 1 5 [6;4] [false;false;false;false;true;false;true;false] 1 [1] [] [].
Proof. exact (certify (Nine 3 1) 1 5 [6;4] [false;false;false;false;true;false;true;false] 1 [1] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_100 : checkedEvent (Nine 3 1) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0].
Proof. exact (certify (Nine 3 1) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_101 : checkedEvent (Nine 3 1) 2 13 [6;2] [false;false;true;false;false;false;true;false] 1 [2] [] [].
Proof. exact (certify (Nine 3 1) 2 13 [6;2] [false;false;true;false;false;false;true;false] 1 [2] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_102 : checkedEvent (Nine 3 1) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0].
Proof. exact (certify (Nine 3 1) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_103 : checkedEvent (Nine 3 1) 3 25 [6;1] [false;false;true;false;true;false;true;true] 1 [3] [] [].
Proof. exact (certify (Nine 3 1) 3 25 [6;1] [false;false;true;false;true;false;true;true] 1 [3] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_104 : checkedEvent (Nine 3 1) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1].
Proof. exact (certify (Nine 3 1) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_105 : checkedEvent (Nine 3 1) 4 25 [6;1] [true;true;false;true;false;true;false;false] 1 [4] [] [].
Proof. exact (certify (Nine 3 1) 4 25 [6;1] [true;true;false;true;false;true;false;false] 1 [4] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_106 : checkedEvent (Nine 3 1) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1].
Proof. exact (certify (Nine 3 1) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_107 : checkedEvent (Nine 3 1) 5 13 [6;2] [true;true;false;true;true;true;false;true] 1 [5] [] [].
Proof. exact (certify (Nine 3 1) 5 13 [6;2] [true;true;false;true;true;true;false;true] 1 [5] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_108 : checkedEvent (Nine 3 1) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1].
Proof. exact (certify (Nine 3 1) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_109 : checkedEvent (Nine 3 1) 6 5 [6;4] [true;true;true;true;false;true;false;true] 1 [6] [] [].
Proof. exact (certify (Nine 3 1) 6 5 [6;4] [true;true;true;true;false;true;false;true] 1 [6] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_110 : checkedEvent (Nine 3 1) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [].
Proof. exact (certify (Nine 3 1) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_111 : checkedEvent (Nine 3 1) 7 1 [5;4] [true;true;true;true;false;false;true;true] 1 [7] [2;7] [0;1].
Proof. exact (certify (Nine 3 1) 7 1 [5;4] [true;true;true;true;false;false;true;true] 1 [7] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_112 : checkedEvent (Nine 3 2) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [].
Proof. exact (certify (Nine 3 2) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_113 : checkedEvent (Nine 3 2) 0 3 [1;0] [false;false;true;true;true;true;true;true] 1 [0] [2;7] [1;0].
Proof. exact (certify (Nine 3 2) 0 3 [1;0] [false;false;true;true;true;true;true;true] 1 [0] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_114 : checkedEvent (Nine 3 2) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0].
Proof. exact (certify (Nine 3 2) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_115 : checkedEvent (Nine 3 2) 1 6 [3;1] [false;true;false;true;false;false;false;false] 1 [1] [] [].
Proof. exact (certify (Nine 3 2) 1 6 [3;1] [false;true;false;true;false;false;false;false] 1 [1] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_116 : checkedEvent (Nine 3 2) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0].
Proof. exact (certify (Nine 3 2) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_117 : checkedEvent (Nine 3 2) 2 14 [5;1] [false;true;false;false;false;true;false;false] 1 [2] [] [].
Proof. exact (certify (Nine 3 2) 2 14 [5;1] [false;true;false;false;false;true;false;false] 1 [2] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_118 : checkedEvent (Nine 3 2) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0].
Proof. exact (certify (Nine 3 2) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_119 : checkedEvent (Nine 3 2) 3 26 [5;2] [false;true;false;false;true;true;false;true] 1 [3] [] [].
Proof. exact (certify (Nine 3 2) 3 26 [5;2] [false;true;false;false;true;true;false;true] 1 [3] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_120 : checkedEvent (Nine 3 2) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1].
Proof. exact (certify (Nine 3 2) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_121 : checkedEvent (Nine 3 2) 4 26 [5;2] [true;false;true;true;false;false;true;false] 1 [4] [] [].
Proof. exact (certify (Nine 3 2) 4 26 [5;2] [true;false;true;true;false;false;true;false] 1 [4] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_122 : checkedEvent (Nine 3 2) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1].
Proof. exact (certify (Nine 3 2) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_123 : checkedEvent (Nine 3 2) 5 14 [5;1] [true;false;true;true;true;false;true;true] 1 [5] [] [].
Proof. exact (certify (Nine 3 2) 5 14 [5;1] [true;false;true;true;true;false;true;true] 1 [5] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_124 : checkedEvent (Nine 3 2) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1].
Proof. exact (certify (Nine 3 2) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_125 : checkedEvent (Nine 3 2) 6 6 [3;1] [true;false;true;false;true;true;true;true] 1 [6] [] [].
Proof. exact (certify (Nine 3 2) 6 6 [3;1] [true;false;true;false;true;true;true;true] 1 [6] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_126 : checkedEvent (Nine 3 2) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [].
Proof. exact (certify (Nine 3 2) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_127 : checkedEvent (Nine 3 2) 7 2 [3;2] [true;true;false;false;true;true;true;true] 1 [7] [2;7] [0;1].
Proof. exact (certify (Nine 3 2) 7 2 [3;2] [true;true;false;false;true;true;true;true] 1 [7] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 2 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_128 : checkedEvent (Nine 3 3) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [].
Proof. exact (certify (Nine 3 3) 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_129 : checkedEvent (Nine 3 3) 0 3 [1;0] [false;false;true;true;true;true;true;true] 1 [0] [2;7] [1;0].
Proof. exact (certify (Nine 3 3) 0 3 [1;0] [false;false;true;true;true;true;true;true] 1 [0] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_130 : checkedEvent (Nine 3 3) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0].
Proof. exact (certify (Nine 3 3) 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_131 : checkedEvent (Nine 3 3) 1 7 [2;0] [false;true;false;true;true;true;true;true] 1 [1] [] [].
Proof. exact (certify (Nine 3 3) 1 7 [2;0] [false;true;false;true;true;true;true;true] 1 [1] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_132 : checkedEvent (Nine 3 3) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0].
Proof. exact (certify (Nine 3 3) 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_133 : checkedEvent (Nine 3 3) 2 15 [4;0] [false;true;true;true;false;true;true;true] 1 [2] [] [].
Proof. exact (certify (Nine 3 3) 2 15 [4;0] [false;true;true;true;false;true;true;true] 1 [2] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_134 : checkedEvent (Nine 3 3) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0].
Proof. exact (certify (Nine 3 3) 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_135 : checkedEvent (Nine 3 3) 3 27 [4;3] [false;true;true;true;false;false;false;true] 1 [3] [] [].
Proof. exact (certify (Nine 3 3) 3 27 [4;3] [false;true;true;true;false;false;false;true] 1 [3] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_136 : checkedEvent (Nine 3 3) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1].
Proof. exact (certify (Nine 3 3) 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_137 : checkedEvent (Nine 3 3) 4 27 [4;3] [true;false;false;false;true;true;true;false] 1 [4] [] [].
Proof. exact (certify (Nine 3 3) 4 27 [4;3] [true;false;false;false;true;true;true;false] 1 [4] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_138 : checkedEvent (Nine 3 3) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1].
Proof. exact (certify (Nine 3 3) 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_139 : checkedEvent (Nine 3 3) 5 15 [4;0] [true;false;false;false;true;false;false;false] 1 [5] [] [].
Proof. exact (certify (Nine 3 3) 5 15 [4;0] [true;false;false;false;true;false;false;false] 1 [5] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_140 : checkedEvent (Nine 3 3) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1].
Proof. exact (certify (Nine 3 3) 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_141 : checkedEvent (Nine 3 3) 6 7 [2;0] [true;false;true;false;false;false;false;false] 1 [6] [] [].
Proof. exact (certify (Nine 3 3) 6 7 [2;0] [true;false;true;false;false;false;false;false] 1 [6] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_142 : checkedEvent (Nine 3 3) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [].
Proof. exact (certify (Nine 3 3) 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_143 : checkedEvent (Nine 3 3) 7 3 [1;0] [true;true;false;false;false;false;false;false] 1 [7] [2;7] [0;1].
Proof. exact (certify (Nine 3 3) 7 3 [1;0] [true;true;false;false;false;false;false;false] 1 [7] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 3 3 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_144 : checkedEvent LargeDesk 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [2;7] [1;0].
Proof. exact (certify LargeDesk 0 0 [7;6] [true;true;true;true;true;true;false;false] 2 [0] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_145 : checkedEvent LargeDesk 0 1 [5;4] [false;false;false;false;true;true;false;false] 1 [0] [] [].
Proof. exact (certify LargeDesk 0 1 [5;4] [false;false;false;false;true;true;false;false] 1 [0] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_146 : checkedEvent LargeDesk 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0].
Proof. exact (certify LargeDesk 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_147 : checkedEvent LargeDesk 1 4 [7;5] [true;true;true;true;true;false;true;false] 1 [1] [2;7] [0;0].
Proof. exact (certify LargeDesk 1 4 [7;5] [true;true;true;true;true;false;true;false] 1 [1] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_148 : checkedEvent LargeDesk 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0].
Proof. exact (certify LargeDesk 2 0 [7;6] [true;false;true;false;false;true;true;false] 2 [2;4;6] [1;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_149 : checkedEvent LargeDesk 2 12 [7;3] [true;true;true;false;true;true;true;false] 1 [2] [2;7] [1;0].
Proof. exact (certify LargeDesk 2 12 [7;3] [true;true;true;false;true;true;true;false] 1 [2] [2;7] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_150 : checkedEvent LargeDesk 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0].
Proof. exact (certify LargeDesk 3 0 [7;6] [true;false;true;false;true;false;false;true] 2 [3;5;6] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_151 : checkedEvent LargeDesk 3 24 [7;0] [true;true;true;false;true;false;false;false] 1 [3] [2;7] [0;0].
Proof. exact (certify LargeDesk 3 24 [7;0] [true;true;true;false;true;false;false;false] 1 [3] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_152 : checkedEvent LargeDesk 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1].
Proof. exact (certify LargeDesk 4 0 [7;6] [false;true;false;true;false;true;true;false] 2 [1;2;4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_153 : checkedEvent LargeDesk 4 24 [7;0] [false;false;false;true;false;true;true;true] 1 [4] [2;7] [1;1].
Proof. exact (certify LargeDesk 4 24 [7;0] [false;false;false;true;false;true;true;true] 1 [4] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_154 : checkedEvent LargeDesk 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1].
Proof. exact (certify LargeDesk 5 0 [7;6] [false;true;false;true;true;false;false;true] 2 [1;3;5] [1;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_155 : checkedEvent LargeDesk 5 12 [7;3] [false;false;false;true;false;false;false;true] 1 [5] [2;7] [0;1].
Proof. exact (certify LargeDesk 5 12 [7;3] [false;false;false;true;false;false;false;true] 1 [5] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_156 : checkedEvent LargeDesk 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1].
Proof. exact (certify LargeDesk 6 0 [7;6] [false;true;true;false;false;true;false;true] 2 [2;3;6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_157 : checkedEvent LargeDesk 6 4 [7;5] [false;false;false;false;false;true;false;true] 1 [6] [2;7] [1;1].
Proof. exact (certify LargeDesk 6 4 [7;5] [false;false;false;false;false;true;false;true] 1 [6] [2;7] [1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_158 : checkedEvent LargeDesk 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [2;7] [0;1].
Proof. exact (certify LargeDesk 7 0 [7;6] [false;false;false;false;false;false;true;true] 2 [7] [2;7] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_159 : checkedEvent LargeDesk 7 1 [5;4] [true;true;true;true;false;false;true;true] 1 [7] [] [].
Proof. exact (certify LargeDesk 7 1 [5;4] [true;true;true;true;false;false;true;true] 1 [7] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
Theorem case_160 : checkedEvent (Nine 1 1) 0 5 [6;4] [false;true;true;false;true;true;false;false] 1 [0;2;3] [1;2] [0;1].
Proof. exact (certify (Nine 1 1) 0 5 [6;4] [false;true;true;false;true;true;false;false] 1 [0;2;3] [1;2] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (cappedExample 1 1 ltac:(split; repeat constructor) ltac:(split; repeat constructor))). Qed.
Theorem case_161 : checkedEvent LargeDesk 3 7 [2;0] [false;true;true;false;true;true;false;false] 1 [0;2;3] [1;2] [0;0].
Proof. exact (certify LargeDesk 3 7 [2;0] [false;true;true;false;true;true;false;false] 1 [0;2;3] [1;2] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 tenth_law)). Qed.
