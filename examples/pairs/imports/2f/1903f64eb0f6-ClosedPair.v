(* Recover the edges of the path from the visible fixed roles and the
   distances. The edge between the last two tips remains free. *)
From Stdlib Require Import Arith List Lia Bool.
Require Import Readers Neighbour VisibleRows Names FixedObserver Realize SevenRoles
               TwoPatterns Places LocalTest StaticFace MappedView.
Import ListNotations.

Section Q.
Variable L:Labels.
Variable k:nat.
Variable g h:Graph L.
Variable f:V (house k)->V L.
Variable b:bool.
Variable o:role.
Hypothesis G:layout (house k) L (net k A b) g f.
Hypothesis O:core o=true.
Hypothesis S0:same L g h (f (room k o)).

Lemma levels i : dist L h (f (room k o)) (f i)=level k o i.
Proof.
  rewrite <- (rows _ _ _ _ S0). exact (depth _ _ _ _ _ _ _ G (from_core k o b O) i).
Qed.
Lemma shown i j : core i=true ->
    adj L h (f (room k i)) (f j)=net k A b (room k i) j.
Proof.
  intro I;rewrite <- (visible_edge _ _ _ _ _ _ S0);[apply (proj2 G)|].
  rewrite (depth _ _ _ _ _ _ _ G (from_core k o b O)).
  cbn [level room];rewrite I;apply bounded.
Qed.
Lemma touch_path r i : core r=true ->
    adj L h (f (room k r)) (f (lane i))=true -> num i=0.
Proof.
  intro H. rewrite (shown _ _ H). change (attached A b r i=true -> num i=0).
  rewrite attach_iff. cbn [exits In];intros [[_ E]|[[<-|[<-|[]]] _]];try discriminate;exact E.
Qed.

Lemma back_one (i:ix (S k)) y : level k o y=hop o Join+2+num i ->
   (forall r,core r=true->adj L h (f (room k r)) (f y)=false) ->
   adj L h (f (lane i)) (f y)=true.
Proof.
  intros E N.
  assert (T:f y<>f (room k o)).
  { intro H;pose proof (levels y) as U;rewrite H,self in U;lia. }
  destruct (down L h _ _ T) as [x [P D]].
  destruct (proj2 (proj1 G) x) as [[r|j] X];subst x;rewrite !levels in D.
  - destruct (core r) eqn:C.
    + pose proof (N _ C) as V;change (adj L h (f (room k r)) (f y)=true) in P;congruence.
    + cbn [level] in D;rewrite C in D. pose proof (inside i);lia.
  - assert (V:num j=num i) by (cbn [level] in D;lia).
    now rewrite (ext j i V) in P.
Qed.

Lemma step_path i j :
   adj L h (f (lane i)) (f (lane j))=true <-> consecutive i j=true.
Proof.
  unfold consecutive;rewrite orb_true_iff,!Nat.eqb_eq;split.
  - intro T. pose proof (far_bound L h (f (room k o)) _ _ T) as D.
    rewrite sym in T. pose proof (far_bound L h (f (room k o)) _ _ T) as C.
    rewrite !levels in D;rewrite !levels in C.
    cbn [level lane] in D,C.
    assert (N:num i<>num j).
    { intro E;rewrite (ext _ _ E),simple in T;discriminate. } lia.
  - intros [E|E].
    + apply back_one;[cbn [level lane];lia|].
      intros r R;apply not_true_is_false;intro V;pose proof (touch_path r _ R V);lia.
    + rewrite sym;apply back_one;[cbn [level lane];lia|].
      intros r R;apply not_true_is_false;intro V;pose proof (touch_path r _ R V);lia.
Qed.

Lemma tip_path r i : core r=false ->
  (adj L h (f (lane i)) (f (room k r))=true <-> num i=k).
Proof.
  intro C;split.
  - intro E;pose proof (far_bound L h (f (room k o)) _ _ E) as D.
    rewrite !levels in D. cbn [level lane room] in D;rewrite C in D;pose proof (inside i);lia.
  - intro E;apply back_one.
    + cbn [level room];rewrite C;lia.
    + intros j J. rewrite (shown _ _ J).
      destruct j,r;try discriminate;reflexivity.
Qed.
Definition switch := adj L h (f (room k End1)) (f (room k End2)).
Lemma closed_rooms r s :
    adj L h (f (room k r)) (f (room k s))=fixed A switch r s.
Proof.
  destruct (core r) eqn:C.
  - rewrite (shown _ _ C);destruct r,s;try discriminate;reflexivity.
  - destruct (core s) eqn:D.
    + rewrite sym,(shown _ _ D);destruct r,s;try discriminate;reflexivity.
    + destruct r,s;try discriminate;try apply simple;[reflexivity|].
      rewrite sym;reflexivity.
Qed.
Lemma room_lane r i :
    adj L h (f (room k r)) (f (lane i))=attached A switch r i.
Proof.
  destruct (core r) eqn:C.
  - rewrite (shown _ _ C);reflexivity.
  - apply eq_true_iff_eq;rewrite sym,(tip_path r _ C),attach_iff.
    destruct r;try discriminate;cbn [entry exits In];intuition discriminate.
Qed.
Theorem locked : layout (house k) L (net k A switch) h f.
Proof.
  split;[apply G|]. intros [r|i] [s|j].
  - apply closed_rooms.
  - apply room_lane.
  - rewrite sym;apply room_lane.
  - apply eq_true_iff_eq. apply step_path.
Qed.
End Q.

Definition member k L g := exists b f,layout (house k) L (net k A b) g f.
Lemma closed_family k L g h : member k L g -> clash L g h -> member k L h.
Proof.
  intros [b [f G]] [u [E W]].
  destruct (core_only L k b f g u G (tested _ _ _ _ E W)) as [o [C U]].
  subst u;exists (switch L k h f),f;apply (locked _ _ g _ _ b o G C E).
Qed.
Lemma unchanged k L g h : member k L g -> same_shape L g h -> member k L h.
Proof.
  intros [b [f G]] R;exists b;exact (switch_shape _ _ _ _ _ _ G R).
Qed.
