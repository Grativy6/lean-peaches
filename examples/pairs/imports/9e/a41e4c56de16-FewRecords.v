From Stdlib Require Import Arith PeanoNat List Bool Lia.
Require Import TwoEndorsements Source17 Footprints HeldRecords.
Import ListNotations.

Definition budget g m a b r n :=
  exists us:list nat,length us<=n /\ forces g m a b us r.
Definition least g m a b r k := forall n,budget g m a b r n <-> k<=n.
Definition short g a b n :=
  exists z l r,path g a z l /\ path g b z r /\ length l+length r<=n.
Definition roster g a b vs :=
  NoDup vs /\ forall x,In x vs <-> reaches g a x \/ reaches g b x.

Lemma trim g a b x l r (p:path g a x l) (q:path g b x r) (left:NoDup l) (right:NoDup r) :
    exists z u v, path g a z u /\ path g b z v /\ NoDup (u++v) /\ incl u l /\ incl v r.
Proof.
  induction p as [y|y s z xs e t ih].
  - exists y,[],r. split;[apply here|]. repeat split;try assumption;apply incl_refl.
  - inversion left as [|x0 xs0 fresh nd];subst.
    destruct (in_dec Nat.eq_dec y r) as [m|nope].
    + destruct (split_path _ _ _ _ q _ m) as [u [v [e0 [back _]]]].
      subst r. exists y,[],u. split;[apply here|]. split;[assumption|]. split.
      * apply NoDup_app_remove_r in right. exact right.
      * split;[intros i []|]. intros i j. apply in_or_app. now left.
    + destruct (ih q nd) as [w [u [v [d [f [disj [s1 s2]]]]]]].
      exists w,(y::u),v. split;[exact (hop e d)|]. split;[assumption|].
      split.
      * constructor;[|assumption]. intro mem. apply in_app_iff in mem.
        destruct mem;[apply fresh;apply s1|apply nope;apply s2];assumption.
      * split;[|assumption]. intros i [<-|m];[now left|right;now apply s1].
Qed.

Theorem shrink g a b us (p:supplied g a b us) : short g a b (length us).
Proof.
  destruct p as [z [l [r [l1 [r1 [a1 b1]]]]]].
  destruct (simple _ _ _ _ l1) as [pl [l2 [t h]]].
  destruct (simple _ _ _ _ r1) as [pr [r2 [s k]]].
  destruct (trim _ _ _ _ _ _ l2 r2 t s) as [w [u [v [l3 [r3 [nd [left right]]]]]]].
  assert (small:incl (u++v) us).
  { intros i mem. apply in_app_iff in mem. destruct mem.
    - apply a1,h,left;assumption.
    - apply b1,k,right;assumption. }
  exists w,u,v. split;[exact l3|]. split;[exact r3|].
  rewrite <-length_app. exact (NoDup_incl_length nd small).
Qed.

Theorem cheap g m a b n : budget g m a b refused n <-> m=false \/ short g a b n.
Proof.
  split.
  - intros [us [lo t]]. apply no in t. destruct t as [e|p];[now left|].
    destruct (shrink _ _ _ _ p) as [z [u [v [q [h up]]]]].
    right. exists z,u,v;repeat split;auto;lia.
  - intros [e|[z [u [v [p [q up]]]]]].
    + exists []. split;[cbn;lia|apply no;auto].
    + exists (u++v). split;[now rewrite length_app|]. apply no. right.
      exists z,u,v. repeat split;try assumption;intros i j;apply in_or_app;auto.
Qed.

Theorem full_price g m a b answer vs (given:tells g m a b answer) (other:answer<>refused)
    (all:roster g a b vs) : least g m a b answer (length vs).
Proof.
  assert (need:forall xs,forces g m a b xs answer -> full g a b xs).
  { destruct answer;[intros xs h;apply yes in h;tauto|contradiction|intros xs h;apply undecided in h;tauto]. }
  intro n. split.
  - intros [xs [len p]]. assert (save:incl vs xs).
    { intros y mem. apply (proj2 all) in mem. destruct (need xs p) as [x z].
      destruct mem;[apply x|apply z];assumption. }
    pose proof (NoDup_incl_length (proj1 all) save);lia.
  - intro fit. exists vs. split;[assumption|]. apply locked;[|assumption].
    split;intros y v;apply (proj2 all);auto.
Qed.

Theorem split_answers g a b : least g false a b refused 0.
Proof. intro n. rewrite cheap. intuition lia. Qed.

Lemma adjacent g a b (p:short g a b 1) :
    a=b \/ In b (parents (g a)) \/ In a (parents (g b)).
Proof.
  destruct p as [z [l [r [h [k c]]]]].
  inversion h as [|x y d s e q];subst.
  - inversion k as [|x y d s e q];subst;[auto|].
    inversion q;subst;cbn in c;auto;lia.
  - cbn in c. assert (r=[]) by (apply length_zero_iff_nil;lia).
    subst r. inversion k;subst. inversion q;subst;cbn in c;auto;lia.
Qed.
