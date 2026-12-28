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
Theorem case_0 : checkedEvent 1 0 [7;6] [true;false;false;true;true;false;true;false] 1 [1;4;5] [1;2] [1;0] [1;2;4] [1;0;1].
Proof. exact (certify 1 0 [7;6] [true;false;false;true;true;false;true;false] 1 [1;4;5] [1;2] [1;0] [1;2;4] [1;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
