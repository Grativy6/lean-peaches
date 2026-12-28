From Stdlib Require Import Arith Bool List.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces.

Definition labels : Row := [1;2;3;4;5;6;7].
Definition pairs : History := flat_map (fun x =>
  map (fun y=>[x;y]) (filter (fun y=>x<?y) labels)) labels.
Definition triples : History := flat_map (fun p =>
  map (fun z=>p++[z]) (filter (fun z=>label p 1<?z) labels)) pairs.
Definition readBits (which s:Row) :=
  fold_left (fun z w => 2*z+label s (7-w)) which 0.
Definition cells (v:History) (r:Row) :=
  let coded := map (readBits r) v in
  map (hits coded) (seq 0 (2^length r)).
Definition links (v:History) := filter (fun p=>forallb (fun n=>n=?2) (cells v p)) pairs.
Definition faces (v:History) := filter (fun p=>forallb (fun n=>n=?1) (cells v p)) triples.
Definition openTable (v:History) :=
  forallb (fun p=>forallb (fun n=>0<?n) (cells v p)) pairs.
Definition mirrored (v:History) :=
  forallb (fun i=>forallb (fun j=>
    label (nth i v []) (7-j)+label (nth (7-i) v []) (7-j)=?1) labels) (seq 0 4).
Definition tag (v l f:History) (a b:bool) :=
  mirrored v=a /\ openTable v=b /\ links v=l /\ faces v=f.
Definition signal (v:History) (r:Row) :=
  map (fun s=>fold_right Nat.add 0 (map (fun i=>label s (7-i)) r) mod 2) v.
Definition extra (a:nat) := map (fun i=>Digit (Answer a i)) Universe.
Definition fixable (v:History) (r:Row) (h y:nat) (g digit:Row) :=
  Render r=v /\ SheetOK r /\ Missing r h /\
  length g=3 /\ In g (faces v) /\ signal v g=digit /\ digit=extra y /\
  Perfect (y::r) /\ (forall x, x<16 -> (Perfect (x::r) <-> x=h \/ x=15-h)).

Lemma certify (v l f:History) (a b:bool)
    (p:mirrored v=a) (q:openTable v=b) (k:links v=l) (d:faces v=f) :
    tag v l f a b.
Proof. exact (conj p (conj q (conj k d))). Qed.

Lemma receipt (v:History) (r:Row) (h y:nat) (g digit:Row)
    (e:Render r=v) (s:length r=7)
    (k:forallb (fun t=>t<?16) r=true)
    (f:AllPairs r=true) (i:(h<?8)=true)
    (d:bagTest (Basis r) (OtherKeys h)=true)
    (w:(y<?16)=true) (j:Key y=h)
    (g3:length g=3) (inc:(if in_dec (list_eq_dec Nat.eq_dec) g (faces v) then true else false)=true)
    (val:signal v g=digit) (ck:digit=extra y) :
    fixable v r h y g digit.
Proof.
  apply Nat.ltb_lt in i. apply Nat.ltb_lt in w.
  assert (valid:forall x,In x r -> x<16).
  { intros x mem. apply Nat.ltb_lt. exact (proj1 (forallb_forall _ _) k x mem). }
  assert (m:Missing r h) by exact (conj i (proj1 (equality_law _ _) d)).
  assert (ok:SheetOK r) by exact (conj s (conj valid (proj1 (keys_law _ valid) f))).
  destruct (in_dec (list_eq_dec Nat.eq_dec) g (faces v)) as [yes|no];[|discriminate].
  refine (conj e (conj ok (conj m (conj g3 (conj yes (conj val (conj ck (conj _ _)))))))).
  - exact (proj2 (repair_law _ _ _ m w) j).
  - intros x p. exact (iff_trans (repair_law _ _ x m p) (two_choices_law _ _ p i)).
Qed.
Definition archive0 : History := [[0;0;1;1;1;1;0];[0;1;0;1;1;0;1];[0;1;1;0;0;1;1];[0;1;1;0;1;0;0];[1;0;0;1;0;1;1];[1;0;0;1;1;0;0];[1;0;1;0;0;1;0];[1;1;0;0;0;0;1]].
Theorem case_0 : tag archive0 [[1;2];[1;4];[1;7];[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[1;2;4];[1;2;7];[1;4;7];[2;4;7];[3;5;6]] true true.
Proof. exact (certify archive0 [[1;2];[1;4];[1;7];[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[1;2;4];[1;2;7];[1;4;7];[2;4;7];[3;5;6]] true true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem parity_0 : fixable archive0 [0;7;11;12;13;10;6] 1 1 [3;5;6] [0;0;0;1;0;1;1;1].
Proof. exact (receipt archive0 [0;7;11;12;13;10;6] 1 1 [3;5;6] [0;0;0;1;0;1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive1 : History := [[0;0;0;1;0;1;1];[0;0;0;1;1;0;0];[0;0;1;0;0;1;0];[0;1;0;0;0;0;1];[1;0;1;1;1;1;0];[1;1;0;1;1;0;1];[1;1;1;0;0;1;1];[1;1;1;0;1;0;0]].
Theorem case_1 : tag archive1 [[1;2];[1;4];[1;7];[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[1;2;4];[1;2;7];[1;4;7];[2;4;7];[3;5;6]] true true.
Proof. exact (certify archive1 [[1;2];[1;4];[1;7];[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[1;2;4];[1;2;7];[1;4;7];[2;4;7];[3;5;6]] true true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem parity_1 : fixable archive1 [0;1;2;12;4;10;9] 7 7 [3;5;6] [0;1;1;1;0;0;0;1].
Proof. exact (receipt archive1 [0;1;2;12;4;10;9] 7 7 [3;5;6] [0;1;1;1;0;0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive2 : History := [[0;0;1;1;1;1;0];[0;1;0;1;1;0;1];[0;1;1;0;0;1;1];[0;1;1;0;1;0;0];[1;0;0;1;0;1;1];[1;0;0;1;1;0;0];[1;0;1;0;0;1;0];[1;1;0;0;0;0;1]].
Theorem case_2 : tag archive2 [[1;2];[1;4];[1;7];[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[1;2;4];[1;2;7];[1;4;7];[2;4;7];[3;5;6]] true true.
Proof. exact (certify archive2 [[1;2];[1;4];[1;7];[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[1;2;4];[1;2;7];[1;4;7];[2;4;7];[3;5;6]] true true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem parity_2 : fixable archive2 [0;7;11;12;13;10;6] 1 1 [3;5;6] [0;0;0;1;0;1;1;1].
Proof. exact (receipt archive2 [0;7;11;12;13;10;6] 1 1 [3;5;6] [0;0;0;1;0;1;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive3 : History := [[0;0;1;0;1;1;0];[0;0;1;1;0;0;1];[0;1;0;0;1;0;1];[0;1;1;1;1;0;0];[1;0;0;0;0;1;1];[1;0;1;1;0;1;0];[1;1;0;0;1;1;0];[1;1;0;1;0;0;1]].
Theorem case_3 : tag archive3 [[1;4];[1;6];[1;7];[2;3];[2;5];[3;5];[4;6];[4;7];[6;7]] [[1;4;6];[1;4;7];[1;6;7];[2;3;5];[4;6;7]] true true.
Proof. exact (certify archive3 [[1;4];[1;6];[1;7];[2;3];[2;5];[3;5];[4;6];[4;7];[6;7]] [[1;4;6];[1;4;7];[1;6;7];[2;3;5];[4;6;7]] true true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem parity_3 : fixable archive3 [0;3;13;5;11;8;6] 1 14 [2;3;5] [1;1;1;0;1;0;0;0].
Proof. exact (receipt archive3 [0;3;13;5;11;8;6] 1 14 [2;3;5] [1;1;1;0;1;0;0;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive4 : History := [[0;0;0;0;0;0;0];[0;0;0;1;1;1;1];[0;1;0;1;0;1;0];[0;1;1;0;0;1;1];[1;0;0;1;1;0;0];[1;0;1;0;1;0;1];[1;1;1;0;0;0;0];[1;1;1;1;1;1;1]].
Theorem case_4 : tag archive4 [[1;4];[1;6];[1;7];[2;3];[2;5];[3;5];[4;6];[4;7];[6;7]] [[1;4;6];[1;4;7];[1;6;7];[2;3;5];[4;6;7]] true true.
Proof. exact (certify archive4 [[1;4];[1;6];[1;7];[2;3];[2;5];[3;5];[4;6];[4;7];[6;7]] [[1;4;6];[1;4;7];[1;6;7];[2;3;5];[4;6;7]] true true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem parity_4 : fixable archive4 [0;3;1;6;4;7;5] 2 2 [2;3;5] [0;0;1;0;1;0;1;1].
Proof. exact (receipt archive4 [0;3;1;6;4;7;5] 2 2 [2;3;5] [0;0;1;0;1;0;1;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive5 : History := [[0;0;0;0;0;0;0];[0;0;0;0;1;1;1];[0;0;1;1;0;0;1];[0;1;0;1;0;1;0];[1;0;1;0;1;0;1];[1;1;0;0;1;1;0];[1;1;1;1;0;0;0];[1;1;1;1;1;1;1]].
Theorem case_5 : tag archive5 [[1;2];[1;4];[1;7];[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[1;2;4];[1;2;7];[1;4;7];[2;4;7];[3;5;6]] true true.
Proof. exact (certify archive5 [[1;2];[1;4];[1;7];[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[1;2;4];[1;2;7];[1;4;7];[2;4;7];[3;5;6]] true true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem parity_5 : fixable archive5 [0;1;2;3;4;5;6] 7 7 [3;5;6] [0;1;1;1;0;0;0;1].
Proof. exact (receipt archive5 [0;1;2;3;4;5;6] 7 7 [3;5;6] [0;1;1;1;0;0;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive6 : History := [[0;0;1;1;1;1;1];[0;1;0;1;1;0;1];[0;1;1;0;0;1;1];[0;1;1;0;1;0;0];[1;0;0;1;0;1;1];[1;0;0;1;1;0;0];[1;0;1;0;0;1;0];[1;1;0;0;0;0;1]].
Theorem case_6 : tag archive6 [[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[2;4;7];[3;5;6]] false true.
Proof. exact (certify archive6 [[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[2;4;7];[3;5;6]] false true eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive7 : History := [[0;0;1;1;1;1;1];[0;1;0;1;1;0;0];[0;1;1;0;0;1;1];[0;1;1;0;1;0;0];[1;0;0;1;0;1;1];[1;0;0;1;1;0;0];[1;0;1;0;0;1;1];[1;1;0;0;0;0;0]].
Theorem case_7 : tag archive7 [[1;4];[1;7];[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[1;4;7];[2;4;7];[3;5;6]] true false.
Proof. exact (certify archive7 [[1;4];[1;7];[2;4];[2;7];[3;5];[3;6];[4;7];[5;6]] [[1;4;7];[2;4;7];[3;5;6]] true false eq_refl eq_refl eq_refl eq_refl). Qed.
