From Stdlib Require Import Arith Bool List.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall FragilePositions ThirtyEight.

Definition putFirst (w:Bits) := atB w 7 :: firstn 7 w.
Definition confirm (i:nat) (r:Row) := map (fun j=>Digit (Rate i j)) r.
Definition checkedEvent (i e:nat) (p:Row) (wire:Bits) (t:nat) (u a v b c:Row) :=
  i<8 /\ e<28 /\ BadPositions e=p /\ length wire=8 /\
  Delivered i e=putFirst wire /\ Extra zero e=t /\ Origins (putFirst wire)=u /\
  LocalCall (putFirst wire)=a /\ confirm i a=v /\
  AnswerDesk (putFirst wire)=b /\ confirm i b=c /\
  CanAsk u b /\ Bill AnswerDesk i=FloorAt i /\ WeightedBill AnswerDesk (Extra zero) i=38.

Lemma certify (i e:nat) (p:Row) (wire:Bits) (t:nat) (u a v b c:Row)
    (si:(i<?8)=true) (se:(e<?28)=true) (pp:BadPositions e=p)
    (k:length wire=8) (x:Delivered i e=putFirst wire)
    (l:Extra zero e=t) (m:Origins (putFirst wire)=u)
    (y:LocalCall (putFirst wire)=a) (z:confirm i a=v)
    (q:AnswerDesk (putFirst wire)=b) (r:confirm i b=c) :
    checkedEvent i e p wire t u a v b c.
Proof.
  apply Nat.ltb_lt in si,se.
  assert (valid:CanAsk u b) by
    (rewrite <-m,<-q,<-x;exact (proj2 (ThirtyEight.valid_law i e si se))).
  exact (conj si (conj se (conj pp (conj k (conj x (conj l (conj m
    (conj y (conj z (conj q (conj r (conj valid (achieve_law i si))))))))))))).
Qed.
Theorem case_0 : checkedEvent 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [1;2] [1;0] [2;7] [0;0].
Proof. exact (certify 1 0 [7;6] [true;false;false;true;true;false;true;false] 2 [1;4;5] [1;2] [1;0] [2;7] [0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
