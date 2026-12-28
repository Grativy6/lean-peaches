From Stdlib Require Import Arith Bool List.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip.

Definition faceFirst (data:Bits) : Bits := atB data 7 :: firstn 7 data.
Definition sourceRows (mode:nat) : Codes := if mode=?1 then Protected else Plain sample.
Definition checkedRows (mode:nat) : Codes := if mode=?0 then Plain sample else Protected.
Definition delivered (mode:nat) (raw:Bits) : Bits := if mode=?1 then faceFirst raw else raw.
Definition assess (mode:nat) (raw:Bits) : Bits := if mode=?2 then Recheck raw else delivered mode raw.
Definition inspected (mode:nat) (used:Bits) : Bits := if mode=?0 then used else faceFirst used.
Definition profile (c:Codes) (x:Bits) : Row := map (fun i=>mismatch (c i) x) Universe.
Definition valid (mode:nat) (raw used:Bits) (wire measure:Row) (verdict:nat) :=
  mode<3 /\ length raw=(if mode=?1 then 8 else 7) /\ length used=(if mode=?0 then 7 else 8) /\
  assess mode raw=inspected mode used /\
  profile (sourceRows mode) (delivered mode raw)=wire /\
  profile (checkedRows mode) (assess mode raw)=measure /\
  Nearest Universe (checkedRows mode) (assess mode raw)=verdict.

Lemma certify (m:nat) (x z:Bits) (a b:Row) (d:nat)
    (h:(m<?3)=true)
    (fr:length x=(if m=?1 then 8 else 7))
    (fz:length z=(if m=?0 then 7 else 8))
    (u:assess m x=inspected m z)
    (v:profile (sourceRows m) (delivered m x)=a)
    (w:profile (checkedRows m) (assess m x)=b)
    (q:Nearest Universe (checkedRows m) (assess m x)=d) :
    valid m x z a b d.
Proof.
  apply Nat.ltb_lt in h.
  exact (conj h (conj fr (conj fz (conj u (conj v (conj w q)))))).
Qed.
Theorem case_0 : valid 1 [false;true;true;false;true;true;false;false] [false;true;true;false;true;true;false;false] [2;4;2;2;6;6;4;6] [2;4;2;2;6;6;4;6] 0.
Proof. exact (certify 1 [false;true;true;false;true;true;false;false] [false;true;true;false;true;true;false;false] [2;4;2;2;6;6;4;6] [2;4;2;2;6;6;4;6] 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
