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
