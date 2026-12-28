From Stdlib Require Import List Arith Lia Bool PeanoNat.
Import ListNotations.

Definition eqN (a b : nat) := a = b.
Definition both (a b : Prop) := a /\ b.
Definition readAt p :=
 let x:=(p-16) mod 49 in
 (if p <? 16 then p+1 else if x <? 34 then x mod 17 else x-33) mod 17.
Definition freq := nat->nat.
Fixpoint total (d:freq) n :=
 match n with 0=>0 | S k=>total d k+d k end.
Definition demand (c:freq) i := 17-c i.
Definition feasible c := total (demand c) 17 <= 16 /\
  forall i, i<17 -> 2*demand c i <= 17.
Definition zig (s:freq) := forall i,i<8 -> s (2*i)<s (2*i+1).
Definition legal (s:freq) := (forall t,t<16 -> s t<17) /\
  forall t,t+1<16 -> s t<>s (S t).
Definition everyZig (p:freq->Prop) := forall s,legal s -> zig s -> p s.
Definition low i a := 16+49*i+a.
Definition high i a := 33+49*i+a.
Definition bridge i a := 49+49*i+(if a=?16 then 0 else if a=?0 then 16 else a).
Definition initial a := if a=?0 then 16 else a-1.
Definition edge (s:freq) t :=
 if t mod 2=?0 then low (t/2) (s t) else high (t/2) (s t).
Definition slot (s:freq) t a :=
 if (t <? 16) && (a=?s t) then edge s t else
 if (0 <? t) && (a=?s (t-1)) then edge s (t-1) else
 if t=?0 then initial a else if t mod 2=?0 then bridge ((t-1)/2) a
 else if s (t-1) <=? a then low (t/2) a else high (t/2) a.
Definition history := list nat.
Fixpoint emit s (l:history) :=
 match l with
 | []=>0
 | a::h=>if a=?hd 17 h then emit s h else slot s (length h) a
 end.
Definition valid (h:history) := Forall (fun i=>i<17) h.
Definition final (out:history->nat) a z :=
  exists h, valid h /\ length h=16 /\ out (a::h)=z.
Definition endsHere s z := final (emit s) 0 z.
Definition good (out:history->nat) :=
  (forall a h, a<17 -> valid h -> length h<=16 -> out h<=out (a::h)) /\
  (forall a h, a<17 -> valid h -> length h<16 -> out (a::a::h)=out (a::h)) /\
  (forall a h, a<17 -> valid h -> length h<=16 -> readAt (out (a::h))=a).
Definition serves k := forall c, feasible c -> exists out,
  good out /\
  (forall a, a<17 -> exists slots:list nat, length slots<=c a /\
     forall z, final out a z -> In z slots) /\
  forall a z, a<17 -> final out a z -> z<k /\ readAt z=a.

Definition ReaderLaw : Prop :=
serves 409
.

Definition EndpointLaw : Prop :=
everyZig (fun s => endsHere s 408)
.

Definition LabelLaw : Prop :=
both (eqN (readAt 408) 0) (eqN (readAt 407) 15)
.

Lemma total_bump (d:freq) a n :
 total (fun i => if i=?a then S (d i) else d i) n =
 total d n + (if a <? n then 1 else 0).
Proof.
  induction n; [reflexivity|]. cbn [total]. rewrite IHn.
  destruct (Nat.ltb_spec0 a n), (Nat.ltb_spec0 a (S n)), (Nat.eqb_spec n a);lia.
Qed.
Lemma more (d:freq) n m : n<=m -> total d n <= total d m.
Proof. intro h. induction h; cbn [total]; lia. Qed.

(* Fill the sixteen demands without exceeding eight in any row.
   Only rows 0 and 1 are needed for padding. *)
Lemma fill n (d:freq) : total d 17+n=16 -> (forall a,a<17->d a<=8) ->
 exists e, total e 17=16 /\ forall a,a<17 -> d a<=e a<=8.
Proof.
  revert d. induction n; intros d size cap.
  - exists d. split; [lia|intros;split;auto].
  - assert (free:exists i,i<2 /\ d i<8).
    { pose proof (more d 2 17 ltac:(lia)) as room.
      change (0+d 0+d 1<=total d 17) in room.
      destruct (Nat.lt_ge_cases (d 0) 8); [exists 0|exists 1];lia. }
    destruct free as [i [small space]].
    destruct (IHn (fun j=>if j=?i then S (d j) else d j)) as [e [len_ valid_]].
    + rewrite total_bump. destruct (Nat.ltb_spec0 i 17);lia.
    + intros j l. destruct (Nat.eqb_spec j i); [subst;lia|apply cap;lia].
    + exists e. split;[assumption|]. intros a hi. specialize (valid_ a hi).
      destruct (Nat.eqb_spec a i);lia.
Qed.

Fixpoint lookup (d:freq) n i :=
 match n with 0=>0 | S k=>if total d k <=? i then k else lookup d k i end.
Definition sorted d := lookup d 17.
Lemma locate d n i : i<total d n ->
 lookup d n i<n /\ total d (lookup d n i)<=i<total d (S (lookup d n i)).
Proof.
  induction n;cbn [total lookup]; [lia|]. intro hi. cbn [total] in IHn.
  destruct (Nat.leb_spec0 (total d n) i); [lia|specialize (IHn ltac:(lia));lia].
Qed.
Lemma below d i a : i<total d 17 -> (sorted d i<a <-> i<total d a).
Proof.
  intro hi. destruct (locate d 17 i hi) as [u [l h]]. unfold sorted. split;intro e.
  - pose proof (more d (S (lookup d 17 i)) a e). lia.
  - destruct (Nat.lt_ge_cases (lookup d 17 i) a); [lia|].
    pose proof (more d a (lookup d 17 i) ltac:(lia));lia.
Qed.

Definition unit a b := if a=?b then 1 else 0.
Definition uses (s:freq) n a := total (fun i=>unit (s i) a) n.

Lemma uses_sorted d n a : n<=total d 17 ->
 uses (sorted d) n a=Nat.min n (total d (S a))-Nat.min n (total d a).
Proof.
  unfold uses. induction n;intro up; [reflexivity|].
  change (total (fun i=>unit (sorted d i) a) n + unit (sorted d n) a=Nat.min (S n) (total d (S a))-Nat.min (S n) (total d a)).
  rewrite IHn by lia. pose proof (below d n a up).
  pose proof (below d n (S a) up). pose proof (more d a (S a) ltac:(lia)).
  unfold unit. destruct (Nat.eqb_spec (sorted d n) a); lia.
Qed.

Definition pos t := if t mod 2=?0 then 7-t/2 else 15-t/2.
Definition turn (s:freq) i := s (pos i).
Lemma reorders s a : uses (turn s) 16 a=uses s 16 a.
Proof.
  unfold uses,turn. cbn [total].
  cbv [pos Nat.modulo Nat.div Nat.divmod Nat.sub Nat.eqb fst snd]. lia.
Qed.

Lemma gap d i j : total d 17=16 -> (forall a,a<17 -> d a<=8) ->
 i+8<=j -> j<16 -> sorted d i<sorted d j.
Proof.
  intros len_ bound size small.
  destruct (locate d 17 j ltac:(lia)) as [hj [lo hi]].
  apply (proj2 (below d i (sorted d j) ltac:(lia))). unfold sorted.
  specialize (bound _ hj). cbn [total] in hi. lia.
Qed.
Lemma half t : t=2*(t/2)+t mod 2 /\ t mod 2<2.
Proof. split;[apply Nat.div_mod|apply Nat.mod_upper_bound];lia. Qed.

Lemma setup c : feasible c -> exists s, legal s /\ zig s /\
  forall a,a<17 -> 17 <= c a + uses s 16 a.
Proof.
  intros [budget cap].
  destruct (fill (16-total (demand c) 17) (demand c) ltac:(lia)
    ltac:(intros a l;specialize (cap a l);lia)) as [d [sum fit]].
  assert (upper:forall a,a<17 ->d a<=8) by (intros;apply fit;auto).
  assert (up:forall t,t<16 -> turn (sorted d) t<17).
  { intros t small. unfold turn,sorted. apply locate.
    unfold pos. destruct (t mod 2=?0);lia. }
  assert (pair:zig (turn (sorted d))).
  { intros i il. unfold turn,pos.
    pose proof (half (2*i)). pose proof (half (2*i+1)).
    destruct (Nat.eqb_spec (2*i mod 2) 0), (Nat.eqb_spec ((2*i+1) mod 2) 0);
      try lia;apply gap;auto;lia. }
  exists (turn (sorted d)). split.
  - split; [assumption|]. intros t h eq. unfold turn,pos in eq.
    pose proof (half t). pose proof (half (S t)).
    destruct (Nat.eqb_spec (t mod 2) 0), (Nat.eqb_spec (S t mod 2) 0); try lia.
    + pose proof (gap d (7-t/2) (15-S t/2) sum upper ltac:(lia) ltac:(lia)). lia.
    + pose proof (gap d (7-S t/2) (15-t/2) sum upper ltac:(lia) ltac:(lia)). lia.
  - split; [assumption|]. intros a small.
    rewrite reorders, uses_sorted by lia.
    pose proof (more d (S a) 17 small) as su.
    specialize (fit a small). unfold demand in fit.
    rewrite sum in su. cbn [total] in su |- *. lia.
Qed.

Lemma labels i a : a<17 ->
 readAt (low i a)=a /\ readAt (high i a)=a /\
 readAt (bridge i a)=a /\ readAt (initial a)=a.
Proof.
  intro validA.
  assert (first : forall b,b<34 -> readAt (16+49*i+b)= b mod 17).
  { intros b small. unfold readAt.
    destruct (Nat.ltb_spec0 (16+49*i+b) 16); [lia|].
    assert (e:b=(16+49*i+b-16) mod 49) by (apply (Nat.mod_unique _ _ i);lia).
    rewrite <- e. destruct (Nat.ltb_spec0 b 34); [apply Nat.mod_small, Nat.mod_upper_bound;lia|lia]. }
  unfold low,high,bridge,initial. repeat split.
  - rewrite first, Nat.mod_small;lia.
  - replace (33+49*i+a) with (16+49*i+(17+a)) by lia.
    rewrite first by lia. symmetry. apply (Nat.mod_unique _ _ 1);lia.
  - destruct (Nat.eqb_spec a 16) as [->|ne].
    + replace (49+49*i+0) with (16+49*i+33) by lia. rewrite first by lia. reflexivity.
    + destruct (Nat.eqb_spec a 0) as [->|nz].
      * unfold readAt. destruct (Nat.ltb_spec0 (49+49*i+16) 16); [lia|].
        assert (e:0=(49+49*i+16-16) mod 49) by (apply (Nat.mod_unique _ _ (S i));lia).
        now rewrite <-e.
      * unfold readAt. destruct (Nat.ltb_spec0 (49+49*i+a) 16); [lia|].
        assert (e:33+a=(49+49*i+a-16) mod 49) by (apply (Nat.mod_unique _ _ i);lia).
        rewrite <-e. destruct (Nat.ltb_spec0 (33+a) 34); [lia|].
        rewrite Nat.mod_small;lia.
  - destruct (Nat.eqb_spec a 0) as [->|nz]; [reflexivity|].
    unfold readAt. destruct (Nat.ltb_spec0 (a-1) 16); [rewrite Nat.mod_small;lia|lia].
Qed.

Lemma edge_ok s t : legal s -> t<16 ->
 readAt (edge s t)=s t /\ edge s t<409.
Proof.
  intros [bound _] small. specialize (bound t small).
  destruct (labels (t/2) (s t) bound) as [lo [hi _]].
  unfold edge. pose proof (half t).
  destruct (Nat.eqb_spec (t mod 2) 0); split;try assumption; unfold low,high;lia.
Qed.

Lemma slot_ok s t a : legal s -> t<=16 -> a<17 ->
 readAt (slot s t a)=a /\ slot s t a<409.
Proof.
  intros ok small la. unfold slot.
  destruct ((t<?16) && (a=?s t)) eqn:e.
  { apply andb_true_iff in e as [lt eq]. apply Nat.ltb_lt in lt.
    apply Nat.eqb_eq in eq. rewrite eq. now apply edge_ok. }
  destruct ((0<?t) && (a=?s (t-1))) eqn:g.
  { apply andb_true_iff in g as [lt eq]. apply Nat.ltb_lt in lt.
    apply Nat.eqb_eq in eq. rewrite eq. apply edge_ok;auto;lia. }
  destruct (labels (t/2) a la) as [l [h [_ f]]].
  pose proof (half t). pose proof (half (t-1)).
  destruct (Nat.eqb_spec t 0); [split;auto;unfold initial;destruct (a=?0);lia|].
  destruct (Nat.eqb_spec (t mod 2) 0).
  - split; [apply (proj1 (proj2 (proj2 (labels _ _ la))))|].
    unfold bridge. destruct (a=?16),(a=?0);lia.
  - destruct (s (t-1)<=?a); split;auto;unfold low,high;lia.
Qed.

Lemma edges_up s t : legal s -> 0<t -> t<16 -> edge s (t-1)<=edge s t.
Proof.
  intros [bound _] p q. specialize (bound (t-1) ltac:(lia)).
  pose proof (half t). pose proof (half (t-1)).
  unfold edge,low,high.
  destruct (Nat.eqb_spec ((t-1) mod 2) 0),(Nat.eqb_spec (t mod 2) 0);lia.
Qed.

Lemma boundaries s t a : legal s -> zig s -> t<=16 -> a<17 ->
 (0<t -> edge s (t-1)<=slot s t a) /\ (t<16 -> slot s t a<=edge s t).
Proof.
  intros ok up small la. unfold slot.
  destruct ((t<?16) && (a=?s t)) eqn:e.
  { apply andb_true_iff in e as [l _]. apply Nat.ltb_lt in l.
    split;auto. intros; now apply edges_up. }
  destruct ((0<?t) && (a=?s (t-1))) eqn:g.
  { apply andb_true_iff in g as [l _]. apply Nat.ltb_lt in l.
    split;auto. intros; now apply edges_up. }
  destruct (Nat.eqb_spec t 0) as [->|tn].
  { split; [lia|]. unfold initial,edge. rewrite Nat.eqb_refl. unfold low.
    destruct (a=?0); lia. }
  pose proof (proj1 ok (t-1) ltac:(lia)).
  pose proof (half t) as ht. pose proof (half (t-1)) as hp.
  unfold edge,low,high.
  destruct (Nat.eqb_spec (t mod 2) 0) as [even|odd].
  - unfold bridge. destruct (Nat.eqb_spec ((t-1) mod 2) 0); [lia|].
    destruct (a=?16),(a=?0);split;lia.
  - specialize (up (t/2) ltac:(lia)).
    replace (2*(t/2)+1) with t in up by lia.
    replace (2*(t/2)) with (t-1) in up by lia.
    destruct (Nat.eqb_spec ((t-1) mod 2) 0); [|lia].
    destruct (Nat.leb_spec0 (s (t-1)) a); split;lia.
Qed.

Lemma touch s i : legal s -> i<16 -> slot s i (s i)=slot s (S i) (s i).
Proof.
  intros [valid_ legal_] small. unfold slot.
  rewrite Nat.eqb_refl. replace (S i-1) with i by lia.
  assert (e : ((S i <? 16) && (s i=?s (S i))) = false).
  { destruct (Nat.ltb_spec0 (S i) 16); [|reflexivity].
    rewrite (proj2 (Nat.eqb_neq _ _) (legal_ i ltac:(lia))). reflexivity. }
  rewrite e, Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) small). reflexivity.
Qed.

Lemma cross s i j a b : legal s -> zig s ->
 i<j -> j<=16 -> a<17 -> b<17 -> slot s i a <= slot s j b.
Proof.
  intros ok up. induction j as [|j ih]; intros lo hi va vb; [lia|].
  pose proof (proj1 (boundaries s (S j) b ok up hi vb) ltac:(lia)) as bottom.
  replace (S j - 1) with j in bottom by lia.
  pose proof (proj2 (boundaries s j a ok up ltac:(lia) va) ltac:(lia)).
  destruct (Nat.eq_dec i j); [subst;lia|]. specialize (ih ltac:(lia) ltac:(lia) va vb).
  pose proof (proj2 (boundaries s j b ok up ltac:(lia) vb) ltac:(lia)). lia.
Qed.

Lemma prior s a h : a<17 -> exists i, i<=length h /\ emit s (a::h) = slot s i a.
Proof.
  intros va. induction h as [|b h ih].
  - exists 0. change (0<=0 /\ (if a=?17 then 0 else slot s 0 a)=slot s 0 a).
    destruct (Nat.eqb_spec a 17);auto;lia.
  - change (exists i, i<=S (length h) /\
           (if a=?b then emit s (b::h) else slot s (S (length h)) a)=slot s i a).
    destruct (Nat.eqb_spec a b) as [->|ne].
    + destruct ih as [i [size eq]]. exists i. split;auto;lia.
    + exists (S (length h));auto.
Qed.

Lemma device s : legal s -> zig s -> good (emit s).
Proof.
  intros ok up. split.
  - intros a [|b h] va track size; [apply Nat.le_0_l|].
    change (emit s (b::h) <= if a=?b then emit s (b::h) else slot s (S (length h)) a).
    destruct (Nat.eqb_spec a b); [lia|].
    inversion track as [|? ? vb vh];subst.
    destruct (prior s b h vb) as [i [l e]]. rewrite e. apply cross;auto;lia.
  - split.
    + intros a h _ _ _. change ((if a=?a then emit s (a::h) else slot s (S (length h)) a)=emit s (a::h)).
      now rewrite Nat.eqb_refl.
    + intros a h va _ size. destruct (prior s a h va) as [i [l e]].
      rewrite e. apply slot_ok;auto;lia.
Qed.

(* One repeated boundary per use of a. *)
Fixpoint sites s a n :=
 match n with
 | 0=>[slot s 0 a]
 | S k=>if s k=?a then sites s a k else slot s (S k) a::sites s a k
 end.
Lemma number s a n : length (sites s a n)+uses s n a=S n.
Proof.
  unfold uses,unit. induction n; [reflexivity|].
  cbn [sites total]. destruct (s n=?a);cbn [length];lia.
Qed.
Lemma covers s a n : legal s -> n<=16 ->
 forall i, i<=n -> In (slot s i a) (sites s a n).
Proof.
  intros ok. induction n; intros size i hi.
  - replace i with 0 by lia. now left.
  - cbn [sites]. destruct (Nat.eqb_spec (s n) a) as [e|e].
    + destruct (Nat.eq_dec i (S n)) as [->|ne].
      * subst a. rewrite <-(touch s n ok ltac:(lia)). apply IHn;lia.
      * apply IHn;lia.
    + destruct (Nat.eq_dec i (S n)) as [->|ne]; [now left|right;apply IHn;lia].
Qed.

Theorem reader_law : ReaderLaw.
Proof.
  intros c ready. destruct (setup _ ready) as [s [ok [up limit]]].
  exists (emit s). split; [now apply device|]. split.
  - intros a va. exists (sites s a 16). split.
    + specialize (limit a va). pose proof (number s a 16). lia.
    + intros z [h [_ [len_ eq]]]. destruct (prior s a h va) as [i [le e]].
      rewrite <-eq,e. apply covers;auto;lia.
  - intros a z va [h [_ [len_ eq]]]. destruct (prior s a h va) as [i [le e]].
    destruct (slot_ok s i a ok ltac:(lia) va). rewrite <-eq,e. auto.
Qed.

Theorem endpoint_law : EndpointLaw.
Proof.
  intros s ok up. exists (repeat 1 16). split.
  - unfold valid. apply Forall_forall. intros x mem. apply repeat_spec in mem. lia.
  - split; [reflexivity|].
    change (slot s 16 0=408).
    specialize (up 7). change (7<8 -> s 14<s 15) in up.
    assert (a:(0=?s 15)=false) by (apply Nat.eqb_neq;lia).
    change ((if 0=?s 15 then edge s 15 else bridge 7 0)=408).
    rewrite a. reflexivity.
Qed.

Theorem label_law : LabelLaw.
Proof. split;reflexivity. Qed.
