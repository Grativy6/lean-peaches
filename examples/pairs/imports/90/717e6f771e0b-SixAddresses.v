From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.
Require Import FirstCatch PrimeWalk ColumnRead.
From Stdlib Require Import Bool.

Definition names (L:list nat) (t:nat->nat) (R:list nat) :=
  forall i,In i L -> In (t i) R.
Definition good n p g i (t:nat->nat) (d:nat->nat->nat) :=
  works (d (t i)) n p g i.
Definition policy N (f t:nat->nat) d L :=
  forall n p g, eligible n p g -> step n p<=N -> clear n p g ->
    In (f (step n p)) L /\ good n p g (f (step n p)) t d.
Definition tagged N b c :=
  exists f t d L R, length L<=b /\ length R<=c /\ names L t R /\ policy N f t d L.
(* For a fixed menu only, the choice can even depend on the complete case. *)
Definition canTag L c :=
  exists t d R, length R<=c /\ names L t R /\
    forall n p g,eligible n p g -> step n p<=23 -> clear n p g ->
    exists i,In i L /\ good n p g i t d.

Definition old := [1;3;6;12;18;28].
Definition freshList := [1;2;6;12;18;28].
Definition hole L (u:nat*nat) :=
  let s:=fst u in let p:=snd u in
  (0 <? s) && (s <=? 23) && (s <? p) && primeb p &&
    forallb (fun i=>(i <? s) || (p <=? i)) L.

Theorem tickets L pairs c :
    forallb (hole L) pairs=true -> NoDup (map snd pairs) ->
    canTag L c -> length pairs<=c.
Proof.
  intros H U [t [d [R [cost [mem ok]]]]].
  assert (inc:incl (map snd pairs) (map (fun tag=>d tag 1) R)).
  { intros p h. apply in_map_iff in h. destruct h as [[s v] [<- y]].
    apply forallb_forall with (x:=(s,v)) in H;[|exact y].
    unfold hole in H;cbn [fst snd] in H.
    rewrite !andb_true_iff,!Nat.ltb_lt,Nat.leb_le,primal in H.
    destruct H as [[[[a k] b] pr] miss].
    destruct (cleanAt s v a b pr) as [C [E clean]].
    destruct (ok _ _ _ C ltac:(lia) clean) as [i [site [_ [inside e]]]].
    apply forallb_forall with (x:=i) in miss;[|easy].
    rewrite orb_true_iff,Nat.ltb_lt,Nat.leb_le in miss.
    rewrite (unit s v i a b pr inside miss) in e.
    apply in_map_iff;exists (t i);split;[easy|auto]. }
  pose proof (NoDup_incl_length U inc) as len;rewrite !length_map in len;lia.
Qed.

Definition five := [(2,3);(4,5);(7,11);(13,17);(19,23)].
Definition four := tl five.
Lemma menuOld c : canTag old c -> 5<=c.
Proof.
  apply (tickets old five c);[vm_compute;easy|].
  cbn [five map snd];repeat constructor;cbn [In];intuition discriminate.
Qed.
Lemma menuNew c : canTag freshList c -> 4<=c.
Proof.
  apply (tickets freshList four c);[vm_compute;easy|].
  cbn [four five tl map snd];repeat constructor;cbn [In];intuition discriminate.
Qed.

Definition isAfter n q :=
  (n <? q) && primeb q && negb (existsb (fun i=>(n <? i) && primeb i) (seq 0 q)).
Lemma isNext n q : isAfter n q=true -> after n=q.
Proof.
  unfold isAfter;rewrite !andb_true_iff,Nat.ltb_lt,primal,negb_true_iff.
  intros [[lo pr] no];apply which;split;[easy|split;[easy|]].
  intros p a b. destruct (le_dec q p);[easy|]. exfalso.
  apply Bool.not_true_iff_false in no;apply no,existsb_exists.
  exists p;rewrite in_seq,andb_true_iff,Nat.ltb_lt,primal;intuition lia.
Qed.

Lemma range_rule s q r n p g i (h:eligible n p g) (pre:clear n p g)
    (a:s<=step n p) (b:step n p<=i) (l:isAfter s q && isAfter q r &&
     (i <=? Nat.min (q+s-2) (r-1))=true) :
    works (readAt q i) n p g i.
Proof.
  rewrite !andb_true_iff,Nat.leb_le in l. destruct l as [[P Q] k].
  apply isNext in P;apply isNext in Q;subst q r. exact (serve s n p g i h pre a b k).
Qed.
Definition pick (oldMenu:bool) s :=
  if s <=? 6 then
    if oldMenu then (if s <=? 3 then oldChoice s else 6) else lowChoice s
  else if s <=? 12 then 12 else if s <=? 18 then 18 else 28.
Definition ink (oldMenu:bool) i :=
  if i <=? (if oldMenu then 3 else 6) then 0 else i.
Definition decode (oldMenu:bool) t :=
  if t =? 0 then plain (if oldMenu then 3 else 5) else
    if t =? 6 then readAt 5 6 else if t =? 12 then readAt 11 12 else
    if t =? 18 then readAt 17 18 else readAt 23 28.
Definition shelf (v:bool) := if v then old else freshList.
Definition colors (v:bool) := if v then [0;6;12;18;28] else [0;12;18;28].

Lemma fixed_policy (v:bool) : policy 23 (pick v) (ink v) (decode v) (shelf v).
Proof.
  intros n p g H cap pre. pose proof H as [[pr [a b]] _].
  assert (pos:0<step n p) by (unfold step;lia).
  unfold pick;unfold good.
  destruct (step n p <=? 6) eqn:x;[apply Nat.leb_le in x|apply Nat.leb_gt in x].
  - destruct v.
    + destruct (step n p <=? 3) eqn:y;[apply Nat.leb_le in y|apply Nat.leb_gt in y].
      * pose proof (baseOld n p g H pre y) as T. unfold oldChoice in *.
        destruct (step n p =? 1);split;try exact T;cbn [shelf old In];auto.
      * split;[cbn [shelf old In];auto|]. exact (range_rule 4 5 7 n p g 6 H pre y x eq_refl).
    + pose proof (baseNew n p g H pre x) as T. unfold lowChoice in *.
      destruct (step n p =? 1), (step n p =? 2);split;try exact T;cbn [shelf freshList In];auto.
  - destruct (step n p <=? 12) eqn:y;[apply Nat.leb_le in y|apply Nat.leb_gt in y].
    + destruct v;split;try exact (range_rule 7 11 13 n p g 12 H pre x y eq_refl);
        cbn [shelf old freshList In];tauto.
    + destruct (step n p <=? 18) eqn:z;[apply Nat.leb_le in z|apply Nat.leb_gt in z].
      * destruct v;split;try exact (range_rule 13 17 19 n p g 18 H pre y z eq_refl);
          cbn [shelf old freshList In];tauto.
      * destruct v;split;try exact (range_rule 19 23 29 n p g 28 H pre z ltac:(lia) eq_refl);
          cbn [shelf old freshList In];tauto.
Qed.

Lemma good_names (v:bool) : names (shelf v) (ink v) (colors v).
Proof.
  intros i h;destruct v;cbn [shelf old freshList In] in h;
   destruct h as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;tauto.
Qed.

Lemma enough (v:bool) c : length (colors v)<=c -> canTag (shelf v) c.
Proof.
  intro H. exists (ink v),(decode v),(colors v);split;[easy|split;[apply good_names|]].
  intros n p g C U T. exists (pick v (step n p));exact (fixed_policy v n p g C U T).
Qed.
Theorem greedy_price c : canTag old c <-> 5<=c.
Proof. split;[apply menuOld|apply (enough true)]. Qed.
Theorem swap_price c : canTag freshList c <-> 4<=c.
Proof. split;[apply menuNew|apply (enough false)]. Qed.
