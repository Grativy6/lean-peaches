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
Definition needed0 (i : nat) := nth i [1;1;1;1;1] 0.
Definition risk0 (i : nat) := nth i [0;0;0;0;0] 0.
Definition words0 (i j : nat) := nth j (nth i [[0];[16;17;18;19];[32;33;34;35;36;37;38;39;40;41];[48;49;50;51;52;53;54;55;56;57;58;59];[64;65;66;67;68;69;70;71]] []) 0.
Theorem positive_0 : LiveGroups 5 counts0.
Proof. exact (positiveCheck counts0 5 eq_refl). Qed.
Theorem limits_0 : power 3=8 /\ power (7-3)=16 /\ Demand 5 16 counts0=5 /\ Floor 5 16 counts0=0 /\ (forall i,i<5 -> Need 16 (counts0 i)=needed0 i /\ Loss 16 (counts0 i)=risk0 i) /\ (Binary 5 7 3 counts0 <-> 5<=8) /\ (forall u v,Letters 5 8 16 counts0 u v -> 0<=Seen 5 counts0 u).
Proof. exact (boundCheck 5 7 3 8 16 counts0 5 0 needed0 risk0 positive_0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem fit_0 : Letters 5 8 16 counts0 (Give 16 counts0) (Keep 16) /\ Seen 5 counts0 (Give 16 counts0)=0 /\ Heads 5 8 (Packed 16 counts0)=5.
Proof. exact (packingCheck 5 8 16 counts0 5 0 positive_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition who0 (i : nat) := nth i [0;1;2;3;4;0;0;0] 0.
Definition which0 (i : nat) := nth i [0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;2;3;0;0;0;0;0;0;0;0;0;0;0;0;0;1;2;3;4;5;6;7;8;9;0;0;0;0;0;0;0;1;2;3;4;5;6;7;8;9;10;11;0;0;0;0;0;1;2;3;4;5;6;7;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0] 0.
Definition actual0 (i : nat) := nth i [0;0;0;0;0] 0.
Theorem book_0 : Letters 5 8 16 counts0 (Early 16 words0) (Late 16 words0).
Proof. exact (tableCheck 5 8 16 counts0 words0 who0 which0 positive_0 eq_refl). Qed.
Theorem obs_0 : Report 5 8 16 counts0 (Loads counts0 (Early 16 words0)) /\ Heads 5 8 (Loads counts0 (Early 16 words0))=5 /\ Seen 5 counts0 (Early 16 words0)=0 /\ (forall i,i<5 -> Differences (counts0 i) (Early 16 words0 i)=actual0 i).
Proof. exact (resultCheck 5 8 16 counts0 words0 5 0 actual0 book_0 eq_refl eq_refl eq_refl). Qed.
