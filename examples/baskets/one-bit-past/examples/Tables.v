From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems OnePast.

Fixpoint allTests (n:nat) (p:nat -> bool) :=
  match n with 0 => true | S x => allTests x p && p x end.

Lemma allTests_iff n p : allTests n p=true <-> forall i,i<n -> p i=true.
Proof.
  induction n as [|n ih].
  - split;intros;try reflexivity;lia.
  - cbn [allTests]. rewrite Bool.andb_true_iff,ih. split.
    + intros [h l] i hi. destruct (Nat.eq_dec i n) as [->|ne];[exact l|apply h;lia].
    + intro h. split;[intros i hi|];apply h;lia.
Qed.

Theorem positiveCheck c n
    (q:allTests n (fun i => 0<?c i)=true) : LiveGroups n c.
Proof. intros i hi. apply Nat.ltb_lt. exact (proj1 (allTests_iff _ _) q i hi). Qed.

Definition Early (s:nat) (w:Matrix) : Matrix := fun i x=>w i x/s.
Definition Late (s:nat) (w:Matrix) : Matrix := fun i x=>w i x mod s.

Theorem boundCheck n b k h s c d l needs risks
    (p:LiveGroups n c) (kb:(k<=?b)=true)
    (size:power k=h) (span:power (b-k)=s)
    (dem:Demand n s c=d) (floorValue:Floor n s c=l)
    (dn:allTests n (fun i=>sameN (Need s (c i)) (needs i))=true)
    (ls:allTests n (fun i=>sameN (Loss s (c i)) (risks i))=true) :
    power k=h /\ power (b-k)=s /\ Demand n s c=d /\ Floor n s c=l /\
    (forall i,i<n -> Need s (c i)=needs i /\ Loss s (c i)=risks i) /\
    (Binary n b k c <-> d<=h) /\
    (forall u v,Letters n h s c u v -> l<=Seen n c u).
Proof.
  assert (hs:0<s) by (rewrite <-span;apply OnePast.power_pos).
  split;[exact size|]. split;[exact span|]. split;[exact dem|]. split;[exact floorValue|].
  split.
  - intros i hi. split;apply Nat.eqb_eq.
    + exact (proj1 (allTests_iff _ _) dn i hi).
    + exact (proj1 (allTests_iff _ _) ls i hi).
  - split.
    + change (k<=b /\ Possible n (power k) (power (b-k)) c <-> d<=h).
      rewrite size,span. apply Nat.leb_le in kb.
      pose proof (exact_law n h s c hs) as e. unfold iffP,both,leN in e. rewrite e,dem. tauto.
    + intros u v r. rewrite <-floorValue. exact (proj1 (unavoidable_law _ _ _ _ _ _ hs r)).
Qed.

Theorem packingCheck n h s c d l (p:LiveGroups n c)
    (hs:(0<?s)=true) (dem:Demand n s c=d) (low:Floor n s c=l)
    (enough:(d<=?h)=true) :
    Letters n h s c (Give s c) (Keep s) /\ Seen n c (Give s c)=l /\
    Heads n h (Packed s c)=d.
Proof.
  apply Nat.ltb_lt in hs. apply Nat.leb_le in enough.
  assert (a:Demand n s c<=h) by lia. destruct (write_law _ _ _ _ hs p a) as [r t].
  split;[exact r|]. split;[exact (eq_trans t low)|].
  exact (eq_trans (proj1 (proj2 (construction_law _ _ _ _ hs p a))) dem).
Qed.

Theorem overCheck n h s c
    (hs:(0<?s)=true) (over:(h<?Demand n s c)=true) :
    ~(exists u v,Letters n h s c u v).
Proof.
  apply Nat.ltb_lt in hs,over. intro code. pose proof (proj2 (width_law n h s c hs) code) as p.
  pose proof (proj2 (proj1 (exact_law _ _ _ _ hs) p)). unfold leN in *. lia.
Qed.

Theorem tableCheck n h s c w owner back
    (p:LiveGroups n c)
    (e:allTests n (fun i=>allTests (c i) (fun x=>
      (Early s w i x<?h) && (Late s w i x<?s) &&
      sameN (owner (Early s w i x)) i && sameN (back (w i x)) x))=true) :
    Letters n h s c (Early s w) (Late s w).
Proof.
  assert (oneRow:forall i x,i<n -> x<c i ->
      (Early s w i x<h /\ Late s w i x<s) /\ owner (Early s w i x)=i /\ back (w i x)=x).
  { intros i x a l.
    pose proof (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) e i a) x l) as t.
    unfold sameN in t. rewrite !andb_true_iff,!Nat.eqb_eq,!Nat.ltb_lt in t. tauto. }
  split;[exact p|]. split.
  - intros i a x l. exact (proj1 (oneRow i x a l)).
  - intros i j x y a b l m eq.
    destruct (oneRow i x a l) as [_ [u v]]. destruct (oneRow j y b m) as [_ [z t]].
    unfold eqN in eq. rewrite eq in u. split;[exact (eq_trans (eq_sym u) z)|].
    intro low. unfold Early in eq. unfold eqN,Late in low.
    assert (data:w i x=w j y).
    { destruct (Nat.eq_dec s 0) as [->|nz].
      - change (w i x=w j y) in low. exact low.
      - pose proof (Nat.div_mod (w i x) s nz) as g.
        pose proof (Nat.div_mod (w j y) s nz) as f. rewrite eq,low in g. congruence. }
    rewrite data in v. exact (eq_trans (eq_sym v) t).
Qed.

Theorem resultCheck n h s c w used loss byGroup
    (r:Letters n h s c (Early s w) (Late s w))
    (u:Heads n h (Loads c (Early s w))=used)
    (e:Seen n c (Early s w)=loss)
    (scores:allTests n (fun i=>sameN (Differences (c i) (Early s w i)) (byGroup i))=true) :
    Report n h s c (Loads c (Early s w)) /\ Heads n h (Loads c (Early s w))=used /\
    Seen n c (Early s w)=loss /\ (forall i,i<n -> Differences (c i) (Early s w i)=byGroup i).
Proof.
  split;[exact (observation_law _ _ _ _ _ _ r)|]. split;[exact u|]. split;[exact e|].
  intros i hi. apply Nat.eqb_eq. exact (proj1 (allTests_iff _ _) scores i hi).
Qed.

Theorem conflictCheck n h s c w i j x y
    (hi:(i<?n)=true) (hj:(j<?n)=true)
    (hx:(x<?c i)=true) (hy:(y<?c j)=true)
    (same:Early s w i x=Early s w j y)
    (bad:(negb (i=?j) || ((Late s w i x=?Late s w j y) && negb (x=?y)))=true) :
    ~ Letters n h s c (Early s w) (Late s w).
Proof.
  apply Nat.ltb_lt in hi,hj,hx,hy. intro p.
  destruct (proj2 (proj2 p) i j x y hi hj hx hy same) as [l t].
  rewrite orb_true_iff,andb_true_iff,!negb_true_iff,!Nat.eqb_neq,Nat.eqb_eq in bad.
  unfold implies,eqN in *. tauto.
Qed.
Definition counts0 (i : nat) := nth i [1;4;10;12;8] 0.
Definition needed0 (i : nat) := nth i [1;1;2;2;1] 0.
Definition risk0 (i : nat) := nth i [0;0;16;32;0] 0.
Definition words0 (i j : nat) := nth j (nth i [[32];[40;41;42;43];[0;1;2;3;4;5;6;7;8;9];[16;17;18;19;20;21;22;23;24;25;26;27];[48;49;50;51;52;53;54;55]] []) 0.
Theorem positive_0 : LiveGroups 5 counts0.
Proof. exact (positiveCheck counts0 5 eq_refl). Qed.
Theorem limits_0 : power 3=8 /\ power (6-3)=8 /\ Demand 5 8 counts0=7 /\ Floor 5 8 counts0=48 /\ (forall i,i<5 -> Need 8 (counts0 i)=needed0 i /\ Loss 8 (counts0 i)=risk0 i) /\ (Binary 5 6 3 counts0 <-> 7<=8) /\ (forall u v,Letters 5 8 8 counts0 u v -> 48<=Seen 5 counts0 u).
Proof. exact (boundCheck 5 6 3 8 8 counts0 7 48 needed0 risk0 positive_0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_0 : Letters 5 8 8 counts0 (Give 8 counts0) (Keep 8) /\ Seen 5 counts0 (Give 8 counts0)=48 /\ Heads 5 8 (Packed 8 counts0)=7.
Proof. exact (packingCheck 5 8 8 counts0 7 48 positive_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who0 (i : nat) := nth i [2;2;3;3;0;1;4;0] 0.
Definition which0 (i : nat) := nth i [0;1;2;3;4;5;6;7;8;9;0;0;0;0;0;0;0;1;2;3;4;5;6;7;8;9;10;11;0;0;0;0;0;0;0;0;0;0;0;0;0;1;2;3;0;0;0;0;0;1;2;3;4;5;6;7;0;0;0;0;0;0;0;0] 0.
Definition actual0 (i : nat) := nth i [0;0;16;32;0] 0.
Theorem book_0 : Letters 5 8 8 counts0 (Early 8 words0) (Late 8 words0).
Proof. exact (tableCheck 5 8 8 counts0 words0 who0 which0 positive_0 eq_refl). Qed.
Theorem obs_0 : Report 5 8 8 counts0 (Loads counts0 (Early 8 words0)) /\ Heads 5 8 (Loads counts0 (Early 8 words0))=7 /\ Seen 5 counts0 (Early 8 words0)=48 /\ (forall i,i<5 -> Differences (counts0 i) (Early 8 words0 i)=actual0 i).
Proof. exact (resultCheck 5 8 8 counts0 words0 7 48 actual0 book_0 eq_refl eq_refl eq_refl). Qed.
Definition counts1 (i : nat) := nth i [1;4;10;12;8] 0.
Definition needed1 (i : nat) := nth i [1;1;2;2;1] 0.
Definition risk1 (i : nat) := nth i [0;0;16;32;0] 0.
Definition words1 (i j : nat) := nth j (nth i [[32];[40;41;42;43];[0;1;2;3;4;8;9;10;11;12];[16;17;18;19;20;21;22;23;24;25;26;27];[48;49;50;51;52;53;54;55]] []) 0.
Theorem positive_1 : LiveGroups 5 counts1.
Proof. exact (positiveCheck counts1 5 eq_refl). Qed.
Theorem limits_1 : power 3=8 /\ power (6-3)=8 /\ Demand 5 8 counts1=7 /\ Floor 5 8 counts1=48 /\ (forall i,i<5 -> Need 8 (counts1 i)=needed1 i /\ Loss 8 (counts1 i)=risk1 i) /\ (Binary 5 6 3 counts1 <-> 7<=8) /\ (forall u v,Letters 5 8 8 counts1 u v -> 48<=Seen 5 counts1 u).
Proof. exact (boundCheck 5 6 3 8 8 counts1 7 48 needed1 risk1 positive_1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_1 : Letters 5 8 8 counts1 (Give 8 counts1) (Keep 8) /\ Seen 5 counts1 (Give 8 counts1)=48 /\ Heads 5 8 (Packed 8 counts1)=7.
Proof. exact (packingCheck 5 8 8 counts1 7 48 positive_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who1 (i : nat) := nth i [2;2;3;3;0;1;4;0] 0.
Definition which1 (i : nat) := nth i [0;1;2;3;4;0;0;0;5;6;7;8;9;0;0;0;0;1;2;3;4;5;6;7;8;9;10;11;0;0;0;0;0;0;0;0;0;0;0;0;0;1;2;3;0;0;0;0;0;1;2;3;4;5;6;7;0;0;0;0;0;0;0;0] 0.
Definition actual1 (i : nat) := nth i [0;0;25;32;0] 0.
Theorem book_1 : Letters 5 8 8 counts1 (Early 8 words1) (Late 8 words1).
Proof. exact (tableCheck 5 8 8 counts1 words1 who1 which1 positive_1 eq_refl). Qed.
Theorem obs_1 : Report 5 8 8 counts1 (Loads counts1 (Early 8 words1)) /\ Heads 5 8 (Loads counts1 (Early 8 words1))=7 /\ Seen 5 counts1 (Early 8 words1)=57 /\ (forall i,i<5 -> Differences (counts1 i) (Early 8 words1 i)=actual1 i).
Proof. exact (resultCheck 5 8 8 counts1 words1 7 57 actual1 book_1 eq_refl eq_refl eq_refl). Qed.
Definition counts2 (i : nat) := nth i [1;4;10;12;8] 0.
Definition needed2 (i : nat) := nth i [1;1;1;1;1] 0.
Definition risk2 (i : nat) := nth i [0;0;0;0;0] 0.
Definition words2 (i j : nat) := nth j (nth i [[0];[16;17;18;19];[32;33;34;35;36;37;38;39;40;41];[48;49;50;51;52;53;54;55;56;57;58;59];[64;65;66;67;68;69;70;71]] []) 0.
Theorem positive_2 : LiveGroups 5 counts2.
Proof. exact (positiveCheck counts2 5 eq_refl). Qed.
Theorem limits_2 : power 3=8 /\ power (7-3)=16 /\ Demand 5 16 counts2=5 /\ Floor 5 16 counts2=0 /\ (forall i,i<5 -> Need 16 (counts2 i)=needed2 i /\ Loss 16 (counts2 i)=risk2 i) /\ (Binary 5 7 3 counts2 <-> 5<=8) /\ (forall u v,Letters 5 8 16 counts2 u v -> 0<=Seen 5 counts2 u).
Proof. exact (boundCheck 5 7 3 8 16 counts2 5 0 needed2 risk2 positive_2 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_2 : Letters 5 8 16 counts2 (Give 16 counts2) (Keep 16) /\ Seen 5 counts2 (Give 16 counts2)=0 /\ Heads 5 8 (Packed 16 counts2)=5.
Proof. exact (packingCheck 5 8 16 counts2 5 0 positive_2 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who2 (i : nat) := nth i [0;1;2;3;4;0;0;0] 0.
Definition which2 (i : nat) := nth i [0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;2;3;0;0;0;0;0;0;0;0;0;0;0;0;0;1;2;3;4;5;6;7;8;9;0;0;0;0;0;0;0;1;2;3;4;5;6;7;8;9;10;11;0;0;0;0;0;1;2;3;4;5;6;7;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0] 0.
Definition actual2 (i : nat) := nth i [0;0;0;0;0] 0.
Theorem book_2 : Letters 5 8 16 counts2 (Early 16 words2) (Late 16 words2).
Proof. exact (tableCheck 5 8 16 counts2 words2 who2 which2 positive_2 eq_refl). Qed.
Theorem obs_2 : Report 5 8 16 counts2 (Loads counts2 (Early 16 words2)) /\ Heads 5 8 (Loads counts2 (Early 16 words2))=5 /\ Seen 5 counts2 (Early 16 words2)=0 /\ (forall i,i<5 -> Differences (counts2 i) (Early 16 words2 i)=actual2 i).
Proof. exact (resultCheck 5 8 16 counts2 words2 5 0 actual2 book_2 eq_refl eq_refl eq_refl). Qed.
Definition counts3 (i : nat) := nth i [1;4;10;12;8] 0.
Definition needed3 (i : nat) := nth i [1;1;1;1;1] 0.
Definition risk3 (i : nat) := nth i [0;0;0;0;0] 0.
Definition words3 (i j : nat) := nth j (nth i [[32];[40;41;42;43];[0;1;2;3;4;5;6;7;8;9];[16;17;18;19;20;21;22;23;24;25;26;27];[48;49;50;51;52;53;54;55]] []) 0.
Theorem positive_3 : LiveGroups 5 counts3.
Proof. exact (positiveCheck counts3 5 eq_refl). Qed.
Theorem limits_3 : power 2=4 /\ power (6-2)=16 /\ Demand 5 16 counts3=5 /\ Floor 5 16 counts3=0 /\ (forall i,i<5 -> Need 16 (counts3 i)=needed3 i /\ Loss 16 (counts3 i)=risk3 i) /\ (Binary 5 6 2 counts3 <-> 5<=4) /\ (forall u v,Letters 5 4 16 counts3 u v -> 0<=Seen 5 counts3 u).
Proof. exact (boundCheck 5 6 2 4 16 counts3 5 0 needed3 risk3 positive_3 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_3 : ~ (exists u v,Letters 5 4 16 counts3 u v).
Proof. exact (overCheck 5 4 16 counts3 eq_refl eq_refl). Qed.
Theorem book_3 : ~ Letters 5 4 16 counts3 (Early 16 words3) (Late 16 words3).
Proof. exact (conflictCheck 5 4 16 counts3 words3 0 1 0 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts4 (i : nat) := nth i [1;4;10;12;8] 0.
Definition needed4 (i : nat) := nth i [1;1;3;3;2] 0.
Definition risk4 (i : nat) := nth i [0;0;32;48;16] 0.
Definition words4 (i j : nat) := nth j (nth i [[32];[40;41;42;43];[0;1;2;3;4;5;6;7;8;9];[16;17;18;19;20;21;22;23;24;25;26;27];[48;49;50;51;52;53;54;55]] []) 0.
Theorem positive_4 : LiveGroups 5 counts4.
Proof. exact (positiveCheck counts4 5 eq_refl). Qed.
Theorem limits_4 : power 4=16 /\ power (6-4)=4 /\ Demand 5 4 counts4=10 /\ Floor 5 4 counts4=96 /\ (forall i,i<5 -> Need 4 (counts4 i)=needed4 i /\ Loss 4 (counts4 i)=risk4 i) /\ (Binary 5 6 4 counts4 <-> 10<=16) /\ (forall u v,Letters 5 16 4 counts4 u v -> 96<=Seen 5 counts4 u).
Proof. exact (boundCheck 5 6 4 16 4 counts4 10 96 needed4 risk4 positive_4 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_4 : Letters 5 16 4 counts4 (Give 4 counts4) (Keep 4) /\ Seen 5 counts4 (Give 4 counts4)=96 /\ Heads 5 16 (Packed 4 counts4)=10.
Proof. exact (packingCheck 5 16 4 counts4 10 96 positive_4 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who4 (i : nat) := nth i [2;2;2;0;3;3;3;0;0;0;1;0;4;4;0;0] 0.
Definition which4 (i : nat) := nth i [0;1;2;3;4;5;6;7;8;9;0;0;0;0;0;0;0;1;2;3;4;5;6;7;8;9;10;11;0;0;0;0;0;0;0;0;0;0;0;0;0;1;2;3;0;0;0;0;0;1;2;3;4;5;6;7;0;0;0;0;0;0;0;0] 0.
Definition actual4 (i : nat) := nth i [0;0;32;48;16] 0.
Theorem book_4 : Letters 5 16 4 counts4 (Early 4 words4) (Late 4 words4).
Proof. exact (tableCheck 5 16 4 counts4 words4 who4 which4 positive_4 eq_refl). Qed.
Theorem obs_4 : Report 5 16 4 counts4 (Loads counts4 (Early 4 words4)) /\ Heads 5 16 (Loads counts4 (Early 4 words4))=10 /\ Seen 5 counts4 (Early 4 words4)=96 /\ (forall i,i<5 -> Differences (counts4 i) (Early 4 words4 i)=actual4 i).
Proof. exact (resultCheck 5 16 4 counts4 words4 10 96 actual4 book_4 eq_refl eq_refl eq_refl). Qed.
Definition counts5 (i : nat) := nth i [2;2] 0.
Definition needed5 (i : nat) := nth i [1;1] 0.
Definition risk5 (i : nat) := nth i [0;0] 0.
Definition words5 (i j : nat) := nth j (nth i [[0;0];[4;5]] []) 0.
Theorem positive_5 : LiveGroups 2 counts5.
Proof. exact (positiveCheck counts5 2 eq_refl). Qed.
Theorem limits_5 : power 1=2 /\ power (3-1)=4 /\ Demand 2 4 counts5=2 /\ Floor 2 4 counts5=0 /\ (forall i,i<2 -> Need 4 (counts5 i)=needed5 i /\ Loss 4 (counts5 i)=risk5 i) /\ (Binary 2 3 1 counts5 <-> 2<=2) /\ (forall u v,Letters 2 2 4 counts5 u v -> 0<=Seen 2 counts5 u).
Proof. exact (boundCheck 2 3 1 2 4 counts5 2 0 needed5 risk5 positive_5 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_5 : Letters 2 2 4 counts5 (Give 4 counts5) (Keep 4) /\ Seen 2 counts5 (Give 4 counts5)=0 /\ Heads 2 2 (Packed 4 counts5)=2.
Proof. exact (packingCheck 2 2 4 counts5 2 0 positive_5 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem book_5 : ~ Letters 2 2 4 counts5 (Early 4 words5) (Late 4 words5).
Proof. exact (conflictCheck 2 2 4 counts5 words5 0 0 0 1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts6 (i : nat) := nth i [2;2] 0.
Definition needed6 (i : nat) := nth i [1;1] 0.
Definition risk6 (i : nat) := nth i [0;0] 0.
Definition words6 (i j : nat) := nth j (nth i [[0;1];[2;3]] []) 0.
Theorem positive_6 : LiveGroups 2 counts6.
Proof. exact (positiveCheck counts6 2 eq_refl). Qed.
Theorem limits_6 : power 1=2 /\ power (3-1)=4 /\ Demand 2 4 counts6=2 /\ Floor 2 4 counts6=0 /\ (forall i,i<2 -> Need 4 (counts6 i)=needed6 i /\ Loss 4 (counts6 i)=risk6 i) /\ (Binary 2 3 1 counts6 <-> 2<=2) /\ (forall u v,Letters 2 2 4 counts6 u v -> 0<=Seen 2 counts6 u).
Proof. exact (boundCheck 2 3 1 2 4 counts6 2 0 needed6 risk6 positive_6 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_6 : Letters 2 2 4 counts6 (Give 4 counts6) (Keep 4) /\ Seen 2 counts6 (Give 4 counts6)=0 /\ Heads 2 2 (Packed 4 counts6)=2.
Proof. exact (packingCheck 2 2 4 counts6 2 0 positive_6 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem book_6 : ~ Letters 2 2 4 counts6 (Early 4 words6) (Late 4 words6).
Proof. exact (conflictCheck 2 2 4 counts6 words6 0 1 1 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts7 (i : nat) := nth i [1] 0.
Definition needed7 (i : nat) := nth i [1] 0.
Definition risk7 (i : nat) := nth i [0] 0.
Definition words7 (i j : nat) := nth j (nth i [[0]] []) 0.
Theorem positive_7 : LiveGroups 1 counts7.
Proof. exact (positiveCheck counts7 1 eq_refl). Qed.
Theorem limits_7 : power 0=1 /\ power (0-0)=1 /\ Demand 1 1 counts7=1 /\ Floor 1 1 counts7=0 /\ (forall i,i<1 -> Need 1 (counts7 i)=needed7 i /\ Loss 1 (counts7 i)=risk7 i) /\ (Binary 1 0 0 counts7 <-> 1<=1) /\ (forall u v,Letters 1 1 1 counts7 u v -> 0<=Seen 1 counts7 u).
Proof. exact (boundCheck 1 0 0 1 1 counts7 1 0 needed7 risk7 positive_7 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_7 : Letters 1 1 1 counts7 (Give 1 counts7) (Keep 1) /\ Seen 1 counts7 (Give 1 counts7)=0 /\ Heads 1 1 (Packed 1 counts7)=1.
Proof. exact (packingCheck 1 1 1 counts7 1 0 positive_7 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who7 (i : nat) := nth i [0] 0.
Definition which7 (i : nat) := nth i [0] 0.
Definition actual7 (i : nat) := nth i [0] 0.
Theorem book_7 : Letters 1 1 1 counts7 (Early 1 words7) (Late 1 words7).
Proof. exact (tableCheck 1 1 1 counts7 words7 who7 which7 positive_7 eq_refl). Qed.
Theorem obs_7 : Report 1 1 1 counts7 (Loads counts7 (Early 1 words7)) /\ Heads 1 1 (Loads counts7 (Early 1 words7))=1 /\ Seen 1 counts7 (Early 1 words7)=0 /\ (forall i,i<1 -> Differences (counts7 i) (Early 1 words7 i)=actual7 i).
Proof. exact (resultCheck 1 1 1 counts7 words7 1 0 actual7 book_7 eq_refl eq_refl eq_refl). Qed.
Definition counts8 (i : nat) := nth i [3;2;2] 0.
Definition needed8 (i : nat) := nth i [1;1;1] 0.
Definition risk8 (i : nat) := nth i [0;0;0] 0.
Definition words8 (i j : nat) := nth j (nth i [[1;2;3];[7;8];[12;13]] []) 0.
Theorem positive_8 : LiveGroups 3 counts8.
Proof. exact (positiveCheck counts8 3 eq_refl). Qed.
Theorem limits_8 : power 2=4 /\ power (4-2)=4 /\ Demand 3 4 counts8=3 /\ Floor 3 4 counts8=0 /\ (forall i,i<3 -> Need 4 (counts8 i)=needed8 i /\ Loss 4 (counts8 i)=risk8 i) /\ (Binary 3 4 2 counts8 <-> 3<=4) /\ (forall u v,Letters 3 4 4 counts8 u v -> 0<=Seen 3 counts8 u).
Proof. exact (boundCheck 3 4 2 4 4 counts8 3 0 needed8 risk8 positive_8 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_8 : Letters 3 4 4 counts8 (Give 4 counts8) (Keep 4) /\ Seen 3 counts8 (Give 4 counts8)=0 /\ Heads 3 4 (Packed 4 counts8)=3.
Proof. exact (packingCheck 3 4 4 counts8 3 0 positive_8 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who8 (i : nat) := nth i [0;1;1;2] 0.
Definition which8 (i : nat) := nth i [0;0;1;2;0;0;0;0;1;0;0;0;0;1;0;0] 0.
Definition actual8 (i : nat) := nth i [0;1;0] 0.
Theorem book_8 : Letters 3 4 4 counts8 (Early 4 words8) (Late 4 words8).
Proof. exact (tableCheck 3 4 4 counts8 words8 who8 which8 positive_8 eq_refl). Qed.
Theorem obs_8 : Report 3 4 4 counts8 (Loads counts8 (Early 4 words8)) /\ Heads 3 4 (Loads counts8 (Early 4 words8))=4 /\ Seen 3 counts8 (Early 4 words8)=1 /\ (forall i,i<3 -> Differences (counts8 i) (Early 4 words8 i)=actual8 i).
Proof. exact (resultCheck 3 4 4 counts8 words8 4 1 actual8 book_8 eq_refl eq_refl eq_refl). Qed.
Definition counts9 (i : nat) := nth i [3;2;2] 0.
Definition needed9 (i : nat) := nth i [1;1;1] 0.
Definition risk9 (i : nat) := nth i [0;0;0] 0.
Definition words9 (i j : nat) := nth j (nth i [[1;2;3];[4;5];[12;13]] []) 0.
Theorem positive_9 : LiveGroups 3 counts9.
Proof. exact (positiveCheck counts9 3 eq_refl). Qed.
Theorem limits_9 : power 2=4 /\ power (4-2)=4 /\ Demand 3 4 counts9=3 /\ Floor 3 4 counts9=0 /\ (forall i,i<3 -> Need 4 (counts9 i)=needed9 i /\ Loss 4 (counts9 i)=risk9 i) /\ (Binary 3 4 2 counts9 <-> 3<=4) /\ (forall u v,Letters 3 4 4 counts9 u v -> 0<=Seen 3 counts9 u).
Proof. exact (boundCheck 3 4 2 4 4 counts9 3 0 needed9 risk9 positive_9 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_9 : Letters 3 4 4 counts9 (Give 4 counts9) (Keep 4) /\ Seen 3 counts9 (Give 4 counts9)=0 /\ Heads 3 4 (Packed 4 counts9)=3.
Proof. exact (packingCheck 3 4 4 counts9 3 0 positive_9 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who9 (i : nat) := nth i [0;1;0;2] 0.
Definition which9 (i : nat) := nth i [0;0;1;2;0;1;0;0;0;0;0;0;0;1;0;0] 0.
Definition actual9 (i : nat) := nth i [0;0;0] 0.
Theorem book_9 : Letters 3 4 4 counts9 (Early 4 words9) (Late 4 words9).
Proof. exact (tableCheck 3 4 4 counts9 words9 who9 which9 positive_9 eq_refl). Qed.
Theorem obs_9 : Report 3 4 4 counts9 (Loads counts9 (Early 4 words9)) /\ Heads 3 4 (Loads counts9 (Early 4 words9))=3 /\ Seen 3 counts9 (Early 4 words9)=0 /\ (forall i,i<3 -> Differences (counts9 i) (Early 4 words9 i)=actual9 i).
Proof. exact (resultCheck 3 4 4 counts9 words9 3 0 actual9 book_9 eq_refl eq_refl eq_refl). Qed.
Definition counts10 (i : nat) := nth i [4] 0.
Definition needed10 (i : nat) := nth i [4] 0.
Definition risk10 (i : nat) := nth i [6] 0.
Definition words10 (i j : nat) := nth j (nth i [[0;1;2;3]] []) 0.
Theorem positive_10 : LiveGroups 1 counts10.
Proof. exact (positiveCheck counts10 1 eq_refl). Qed.
Theorem limits_10 : power 2=4 /\ power (2-2)=1 /\ Demand 1 1 counts10=4 /\ Floor 1 1 counts10=6 /\ (forall i,i<1 -> Need 1 (counts10 i)=needed10 i /\ Loss 1 (counts10 i)=risk10 i) /\ (Binary 1 2 2 counts10 <-> 4<=4) /\ (forall u v,Letters 1 4 1 counts10 u v -> 6<=Seen 1 counts10 u).
Proof. exact (boundCheck 1 2 2 4 1 counts10 4 6 needed10 risk10 positive_10 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_10 : Letters 1 4 1 counts10 (Give 1 counts10) (Keep 1) /\ Seen 1 counts10 (Give 1 counts10)=6 /\ Heads 1 4 (Packed 1 counts10)=4.
Proof. exact (packingCheck 1 4 1 counts10 4 6 positive_10 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who10 (i : nat) := nth i [0;0;0;0] 0.
Definition which10 (i : nat) := nth i [0;1;2;3] 0.
Definition actual10 (i : nat) := nth i [6] 0.
Theorem book_10 : Letters 1 4 1 counts10 (Early 1 words10) (Late 1 words10).
Proof. exact (tableCheck 1 4 1 counts10 words10 who10 which10 positive_10 eq_refl). Qed.
Theorem obs_10 : Report 1 4 1 counts10 (Loads counts10 (Early 1 words10)) /\ Heads 1 4 (Loads counts10 (Early 1 words10))=4 /\ Seen 1 counts10 (Early 1 words10)=6 /\ (forall i,i<1 -> Differences (counts10 i) (Early 1 words10 i)=actual10 i).
Proof. exact (resultCheck 1 4 1 counts10 words10 4 6 actual10 book_10 eq_refl eq_refl eq_refl). Qed.
Definition counts11 (i : nat) := nth i [4] 0.
Definition needed11 (i : nat) := nth i [1] 0.
Definition risk11 (i : nat) := nth i [0] 0.
Definition words11 (i j : nat) := nth j (nth i [[0;1;2;3]] []) 0.
Theorem positive_11 : LiveGroups 1 counts11.
Proof. exact (positiveCheck counts11 1 eq_refl). Qed.
Theorem limits_11 : power 0=1 /\ power (2-0)=4 /\ Demand 1 4 counts11=1 /\ Floor 1 4 counts11=0 /\ (forall i,i<1 -> Need 4 (counts11 i)=needed11 i /\ Loss 4 (counts11 i)=risk11 i) /\ (Binary 1 2 0 counts11 <-> 1<=1) /\ (forall u v,Letters 1 1 4 counts11 u v -> 0<=Seen 1 counts11 u).
Proof. exact (boundCheck 1 2 0 1 4 counts11 1 0 needed11 risk11 positive_11 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_11 : Letters 1 1 4 counts11 (Give 4 counts11) (Keep 4) /\ Seen 1 counts11 (Give 4 counts11)=0 /\ Heads 1 1 (Packed 4 counts11)=1.
Proof. exact (packingCheck 1 1 4 counts11 1 0 positive_11 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who11 (i : nat) := nth i [0] 0.
Definition which11 (i : nat) := nth i [0;1;2;3] 0.
Definition actual11 (i : nat) := nth i [0] 0.
Theorem book_11 : Letters 1 1 4 counts11 (Early 4 words11) (Late 4 words11).
Proof. exact (tableCheck 1 1 4 counts11 words11 who11 which11 positive_11 eq_refl). Qed.
Theorem obs_11 : Report 1 1 4 counts11 (Loads counts11 (Early 4 words11)) /\ Heads 1 1 (Loads counts11 (Early 4 words11))=1 /\ Seen 1 counts11 (Early 4 words11)=0 /\ (forall i,i<1 -> Differences (counts11 i) (Early 4 words11 i)=actual11 i).
Proof. exact (resultCheck 1 1 4 counts11 words11 1 0 actual11 book_11 eq_refl eq_refl eq_refl). Qed.
Definition counts12 (i : nat) := nth i [4;4] 0.
Definition needed12 (i : nat) := nth i [1;1] 0.
Definition risk12 (i : nat) := nth i [0;0] 0.
Definition words12 (i j : nat) := nth j (nth i [[0;1;2;3];[4;5;6;7]] []) 0.
Theorem positive_12 : LiveGroups 2 counts12.
Proof. exact (positiveCheck counts12 2 eq_refl). Qed.
Theorem limits_12 : power 1=2 /\ power (3-1)=4 /\ Demand 2 4 counts12=2 /\ Floor 2 4 counts12=0 /\ (forall i,i<2 -> Need 4 (counts12 i)=needed12 i /\ Loss 4 (counts12 i)=risk12 i) /\ (Binary 2 3 1 counts12 <-> 2<=2) /\ (forall u v,Letters 2 2 4 counts12 u v -> 0<=Seen 2 counts12 u).
Proof. exact (boundCheck 2 3 1 2 4 counts12 2 0 needed12 risk12 positive_12 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_12 : Letters 2 2 4 counts12 (Give 4 counts12) (Keep 4) /\ Seen 2 counts12 (Give 4 counts12)=0 /\ Heads 2 2 (Packed 4 counts12)=2.
Proof. exact (packingCheck 2 2 4 counts12 2 0 positive_12 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who12 (i : nat) := nth i [0;1] 0.
Definition which12 (i : nat) := nth i [0;1;2;3;0;1;2;3] 0.
Definition actual12 (i : nat) := nth i [0;0] 0.
Theorem book_12 : Letters 2 2 4 counts12 (Early 4 words12) (Late 4 words12).
Proof. exact (tableCheck 2 2 4 counts12 words12 who12 which12 positive_12 eq_refl). Qed.
Theorem obs_12 : Report 2 2 4 counts12 (Loads counts12 (Early 4 words12)) /\ Heads 2 2 (Loads counts12 (Early 4 words12))=2 /\ Seen 2 counts12 (Early 4 words12)=0 /\ (forall i,i<2 -> Differences (counts12 i) (Early 4 words12 i)=actual12 i).
Proof. exact (resultCheck 2 2 4 counts12 words12 2 0 actual12 book_12 eq_refl eq_refl eq_refl). Qed.
Definition counts13 (i : nat) := nth i [1;1] 0.
Definition needed13 (i : nat) := nth i [1;1] 0.
Definition risk13 (i : nat) := nth i [0;0] 0.
Definition words13 (i j : nat) := nth j (nth i [[0];[1]] []) 0.
Theorem positive_13 : LiveGroups 2 counts13.
Proof. exact (positiveCheck counts13 2 eq_refl). Qed.
Theorem limits_13 : power 0=1 /\ power (2-0)=4 /\ Demand 2 4 counts13=2 /\ Floor 2 4 counts13=0 /\ (forall i,i<2 -> Need 4 (counts13 i)=needed13 i /\ Loss 4 (counts13 i)=risk13 i) /\ (Binary 2 2 0 counts13 <-> 2<=1) /\ (forall u v,Letters 2 1 4 counts13 u v -> 0<=Seen 2 counts13 u).
Proof. exact (boundCheck 2 2 0 1 4 counts13 2 0 needed13 risk13 positive_13 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_13 : ~ (exists u v,Letters 2 1 4 counts13 u v).
Proof. exact (overCheck 2 1 4 counts13 eq_refl eq_refl). Qed.
Theorem book_13 : ~ Letters 2 1 4 counts13 (Early 4 words13) (Late 4 words13).
Proof. exact (conflictCheck 2 1 4 counts13 words13 0 1 0 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
