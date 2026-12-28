(* Two conflict families on exactly 8 + k labels. The first is the
   path-and-fork family of #032. For the second we extend its eight-label
   example by replacing 2--3 with a path. Only 0--2 is switched. *)
From Stdlib Require Import Arith List Lia Bool.
Require Import Neighbour Names SevenRoles Places.
Import ListNotations.
Inductive family := A | B.
Definition fixed (p:family) (b:bool) (i j:role) :=
  match p with
  | A=>match i,j with
    | Eye,Arm|Arm,Eye|Eye,Side|Side,Eye|Eye,Bend|Bend,Eye
    | Arm,Join|Join,Arm|Side,Bend|Bend,Side|Bend,Join|Join,Bend=>true
    | End1,End2|End2,End1=>b
    | _,_=>false end
  | B=>match i,j with
    | Eye,Side|Side,Eye|Arm,Bend|Bend,Arm|Side,Join|Join,Side
    | Bend,End1|End1,Bend|Bend,End2|End2,Bend
    | Join,End1|End1,Join|Join,End2|End2,Join|End1,End2|End2,End1=>true
    | _,_=>false end
  end.
Definition entry (p:family) := match p with A=>Join|B=>Side end.
Definition exits (p:family) (b:bool) :=
 match p with A=>[End1;End2] | B=>if b then [Arm;Eye] else [Arm] end.
Definition hook p b r (k:nat) : option (ix (S k)) :=
 if eqRole r (entry p) then Some (head k)
 else if in_dec eqRole r (exits p b) then Some (top k) else None.
Definition attached p b r {k} (i:ix (S k)) :=
 match hook p b r k with Some y=>num i=?num y |None=>false end.
Definition consecutive {n} (i j:ix n) := (S (num i)=?num j)||(S (num j)=?num i).
Definition net k p b (x y:labelset k) :=
 match x,y with
 | inl i,inl j=>fixed p b i j
 | inl i,inr j=>attached p b i j
 | inr i,inl j=>attached p b j i
 | inr i,inr j=>consecutive i j
 end.

Lemma no_entry p b : ~ In (entry p) (exits p b).
Proof. destruct p,b;cbn;intuition discriminate. Qed.
Lemma attach_iff p b i k (v:ix (S k)) : attached p b i v=true <->
  (i=entry p /\ num v=0) \/ (In i (exits p b) /\ num v=k).
Proof.
  unfold attached,hook;destruct (eqRole i (entry p)) as [->|N].
  - rewrite Nat.eqb_eq;change (num (head k)) with 0.
    pose proof (no_entry p b);tauto.
  - destruct (in_dec eqRole i (exits p b)).
    + rewrite Nat.eqb_eq. change (num (top k)) with k;tauto.
    + intuition discriminate.
Qed.

Lemma net_sym k p b x y : net k p b x y=net k p b y x.
Proof.
  destruct x as [u|v], y as [w|z];try reflexivity.
  - destruct p,u,w;reflexivity.
  - apply orb_comm.
Qed.
Lemma loop k p b x : net k p b x x=false.
Proof.
  destruct x as [u|v].
  - destruct p,u;reflexivity.
  - unfold net,consecutive. rewrite orb_false_iff,!Nat.eqb_neq;lia.
Qed.

Definition valence k p b x := length (neighbours (house k) (net k p b) x).
Definition count_room p b i :=
  length (filter (fixed p b i) positions)+
   (if eqRole i (entry p) then 1 else if in_dec eqRole i (exits p b) then 1 else 0).
Lemma gather k p b i : valence k p b (room k i)=count_room p b i.
Proof.
  unfold valence,neighbours.
  change (length (filter (net k p b (room k i))
    (map (room k) positions++map lane (indices (S k))))=count_room p b i).
  rewrite filter_app,length_app.
  assert (Y:filter (net k p b (room k i)) (map (room k) positions)=
      map (room k) (filter (fixed p b i) positions)).
  { generalize positions;intro xs;induction xs;[reflexivity|].
    cbn [map filter];change (net k p b (room k i) (room k a)) with (fixed p b i a).
    rewrite IHxs;destruct (fixed p b i a);reflexivity. }
  rewrite Y,length_map. unfold count_room. f_equal.
  assert (Z:filter (net k p b (room k i)) (map lane (indices (S k)))=
      map lane (filter (attached p b i) (indices (S k)))).
  { generalize (indices (S k));intro xs;induction xs;[reflexivity|].
    cbn [map filter];change (net k p b (room k i) (lane a)) with (attached p b i a).
    rewrite IHxs;destruct (attached p b i a);reflexivity. }
  rewrite Z,length_map. unfold attached,hook.
  assert (R:forall y:ix (S k),length (filter (fun v=>num v=?num y) (indices (S k)))=1).
  { intro y. change (length (filter (fun v=>num v=?num y) (indices (S k)))=length [y]).
    apply nodup_len;[apply NoDup_filter,Places.unique|constructor;[easy|constructor]|].
    intro w;rewrite filter_In,Nat.eqb_eq. cbn [In].
    split;[intros [_ T];left;symmetry;apply ext,T|].
    intros [<-|[]];split;[apply listed|easy]. }
  destruct (eqRole i (entry p));[apply R|]. destruct (in_dec eqRole i (exits p b));[apply R|].
  rewrite squash by easy;reflexivity.
Qed.

Definition pick k i : ix (S k) :=
  exist _ (Nat.min i k) (proj2 (Nat.lt_succ_r _ _) (Nat.le_min_r _ _)).
Lemma chosen k i : i<=k -> num (pick k i)=i.
Proof. intro I;exact (Nat.min_l _ _ I). Qed.
Definition before {k} p (i:ix (S k)) :=
  if num i=?0 then room k (entry p) else lane (pick k (num i-1)).
Definition after {k} p b (i:ix (S k)) :=
  if num i=?k then map (room k) (exits p b) else [lane (pick k (S (num i)))].
Definition contacts {k} p b (i:ix (S k)) := before p i::after p b i.
Lemma contacts_old k p b (i:ix (S k)) r :
   In (room k r) (contacts p b i) <->
   (r=entry p /\ num i=0) \/ (In r (exits p b) /\ num i=k).
Proof.
  unfold contacts,before,after;cbn [In].
  destruct (Nat.eqb_spec (num i) 0),(Nat.eqb_spec (num i) k);
    try rewrite in_map_iff;cbn [In];unfold room,lane;firstorder congruence.
Qed.
Lemma contacts_path k p b (i j:ix (S k)) :
   In (lane j) (contacts p b i) <->
    S (num i)=num j \/ S (num j)=num i.
Proof.
  pose proof (inside i). unfold contacts,before,after;cbn [In].
  assert (U: forall a,lane a=lane j <-> num a=num j).
  { intro a;unfold lane;split;[now injection 1;intro;subst|intro E;now rewrite (ext _ _ E)]. }
  assert (D:~In (lane j) (map (room k) (exits p b))).
  { rewrite in_map_iff. intros [y [E _]];discriminate. }
  pose proof (inside j).
  destruct (Nat.eqb_spec (num i) 0),(Nat.eqb_spec (num i) k);
     cbn [In];rewrite ?U;try rewrite (chosen k (num i-1)) by lia;
     try rewrite (chosen k (S (num i))) by lia;intuition (try discriminate;lia).
Qed.
Lemma contacts_iff k p b (i:ix (S k)) v :
    net k p b (lane i) v=true <-> In v (contacts p b i).
Proof.
  destruct v as [a|j].
  - change (attached p b a i=true <-> In (room k a) (contacts p b i)).
    rewrite attach_iff,contacts_old;tauto.
  - change (consecutive i j=true <-> In (lane j) (contacts p b i)).
    rewrite contacts_path;unfold consecutive;rewrite orb_true_iff,!Nat.eqb_eq;tauto.
Qed.
Lemma clean k p b (i:ix (S k)) : NoDup (contacts p b i).
Proof.
  unfold contacts,before,after.
  pose proof (inside i) as I.
  destruct (Nat.eqb_spec (num i) 0),(Nat.eqb_spec (num i) k);try
     (destruct p,b;cbn [entry exits map];unfold room,lane; repeat rewrite NoDup_cons_iff;cbn [In];intuition discriminate || constructor).
  assert (N:lane (pick k (num i-1))<>lane (pick k (S (num i)))).
  { intro T;pose proof (f_equal (fun x:labelset k=>match x with inl _=>0 | inr j=>num j end) T) as W.
    change (num (pick k (num i-1))=num (pick k (S (num i)))) in W.
    rewrite (chosen k (num i-1)),(chosen k (S (num i))) in W by lia;lia. }
  repeat constructor;cbn;intuition congruence.
Qed.
Theorem count_lane k p b (i:ix (S k)) :
   valence k p b (lane i)= if num i=?k then S (length (exits p b)) else 2.
Proof.
  transitivity (length (contacts p b i)).
  - unfold valence,neighbours. apply nodup_len.
    + apply NoDup_filter,once.
    + apply clean.
    + intro v;rewrite filter_In,contacts_iff;pose proof (every (house k) v);tauto.
  - unfold contacts,after. destruct (Nat.eqb _ _);[cbn [length];now rewrite length_map|reflexivity].
Qed.
