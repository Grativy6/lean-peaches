(* At most four cubic roles on the first side. The closed example on
   the second side has at least five named cubic vertices. *)
From Stdlib Require Import Arith Bool List Lia.
Require Import Readers Neighbour Names FixedObserver SevenRoles TwoPatterns
        Places ClosedPair.
Import ListNotations.
Definition few k := [room k Eye;room k Bend;room k Join;lane (top k)].
Definition several k := [room k Side;room k Bend;room k Join;room k End1;room k End2].
Lemma sparse k b i : valence k A b i=3 -> In i (few k).
Proof.
  destruct i as [r|j].
  - change (valence k A b (room k r)=3 -> In (room k r) (few k)).
    rewrite gather. destruct r,b;cbn [few In];try discriminate;tauto.
  - change (valence k A b (lane j)=3 -> In (lane j) (few k)).
    rewrite count_lane. destruct (Nat.eqb_spec (num j) k);[|discriminate].
    replace j with (top k) by (apply ext;exact (eq_sym e)).
    cbn [few In];tauto.
Qed.
Lemma rich k i : In i (several k) -> valence k B true i=3.
Proof.
  cbn [several In]. intros [<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite gather;reflexivity.
Qed.
Lemma separate k L g f : layout (house k) L (net k B true) g f -> ~member k L g.
Proof.
  intros F [b [r R]].
  assert (U:NoDup (map f (several k))).
  { apply nodup_image;[exact (proj1 (proj1 F))|].
    unfold several,room;repeat rewrite NoDup_cons_iff;cbn [In];intuition discriminate || constructor. }
  assert (M:incl (map f (several k)) (map r (few k))).
  { intros y Q;apply in_map_iff in Q as [i [<- I]].
    destruct (proj2 (proj1 R) (f i)) as [j J].
    rewrite in_map_iff;exists j;split;[assumption|].
    apply (sparse k b);unfold valence.
    rewrite <- (at_degree _ _ _ _ _ R),J,(at_degree _ _ _ _ _ F).
    now apply rich. }
  pose proof (NoDup_incl_length U M) as N. rewrite !length_map in N.
  change (5<=4) in N;lia.
Qed.
