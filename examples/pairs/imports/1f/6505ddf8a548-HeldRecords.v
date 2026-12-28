From Stdlib Require Import Arith PeanoNat List Bool Lia.
Require Import TwoEndorsements Source17 Footprints.
Import ListNotations.

Definition agrees (g h:graph) us := forall x,In x us -> g x=h x.
Definition forces g m a b us r := forall h,agrees g h us -> tells h m a b r.
Definition supplied g a b us := exists z l r,path g a z l /\ path g b z r /\ incl l us /\ incl r us.
Definition full g a b us := covers g a us /\ covers g b us.
Definition fill (g:graph) us e : graph := fun i=>if in_dec Nat.eq_dec i us then g i else e.

Lemma present g us e : agrees g (fill g us e) us.
Proof. intros x mem. unfold fill. destruct (in_dec Nat.eq_dec x us);[reflexivity|contradiction]. Qed.
Lemma actual g m a b us r (p:forces g m a b us r) : tells g m a b r.
Proof. apply p. intros x _;reflexivity. Qed.

Lemma carry g h us x y l (eq:agrees g h us) (p:path g x y l) (sub:incl l us) : path h x y l.
Proof.
  induction p as [x|a b c s e q ih].
  - apply here.
  - rewrite (eq a (sub _ (in_eq _ _))) in e. apply (hop e). apply ih.
    intros z u. apply sub. now right.
Qed.

Lemma behind g us x y l (p:path (fill g us gap) x y l) : path g x y l /\ incl l us.
Proof.
  induction p as [x|a b c s e q ih].
  - split;[apply here|intros z []].
  - assert (k:In a us).
    { unfold fill in e. destruct (in_dec Nat.eq_dec a us);[assumption|contradiction]. }
    rewrite <-(present g us gap a k) in e.
    split;[exact (hop e (proj1 ih))|].
    intros z [<-|u];[exact k|apply (proj2 ih),u].
Qed.

Theorem no g m a b us : forces g m a b us refused <-> m=false \/ supplied g a b us.
Proof.
  split.
  - intro p. destruct (p _ (present g us gap)) as [e|[z [[l t] [r q]]]];[now left|].
    destruct (behind _ _ _ _ _ t). destruct (behind _ _ _ _ _ q).
    right;exists z,l,r;auto.
  - intros [e|[z [l [r [t [q [i j]]]]]]] h agree;[now left|].
    right;exists z;split.
    + exists l;exact (carry _ _ _ _ _ _ agree t i).
    + exists r;exact (carry _ _ _ _ _ _ agree q j).
Qed.

Lemma step g s x y (r:reaches g s x) (e:In y (parents (g x))) : reaches g s y.
Proof.
  destruct r as [l p]. exists (l++[x]). exact (append _ _ _ _ _ _ p (hop e (here _))).
Qed.

Lemma reflect_path g h us s x y l (eq:agrees g h us) (covered:covers g s us)
    (p:path h x y l) (inG:reaches g s x) : path g x y l.
Proof.
  induction p as [x|a b c t e q ih];[apply here|].
  rewrite <-(eq _ (covered _ inG)) in e.
  exact (hop e (ih (step _ _ _ _ inG e))).
Qed.

Lemma unchanged g h us s y l (eq:agrees g h us) (covered:covers g s us) :
    path g s y l <-> path h s y l.
Proof.
  split.
  - intro p. apply (carry _ _ _ _ _ _ eq p). intros z u. apply covered.
    exact (footprint _ _ _ _ p _ u).
  - intro p. apply (reflect_path _ _ _ _ _ _ _ eq covered p). exists [];apply here.
Qed.

Lemma still g h us s (eq:agrees g h us) (covered:covers g s us) : covers h s us.
Proof.
  intros x [l p]. apply covered. exists l. apply (proj2 (unchanged _ _ _ _ _ _ eq covered)),p.
Qed.

Lemma stable g h us s (eq:agrees g h us) (covered:covers g s us) : closed g s <-> closed h s.
Proof.
  split;intros [k v];exists k;intros y l p.
  - apply (proj2 (unchanged _ _ _ _ _ _ eq covered)) in p.
    rewrite <-(eq y ltac:(apply covered;now exists l)). exact (v _ _ p).
  - rewrite (eq y ltac:(apply covered;now exists l)). apply v.
    apply (proj1 (unchanged _ _ _ _ _ _ eq covered)),p.
Qed.

Lemma locked g m a b us r (all:full g a b us) (ans:tells g m a b r) : forces g m a b us r.
Proof.
  intros h eq. destruct all as [x y].
  assert (same:meeting g a b <-> meeting h a b).
  { split;intros [z [[l t] [k p]]];exists z;split;[exists l|exists k|exists l|exists k].
    - exact (proj1 (unchanged _ _ _ _ _ _ eq x) t).
    - exact (proj1 (unchanged _ _ _ _ _ _ eq y) p).
    - exact (proj2 (unchanged _ _ _ _ _ _ eq x) t).
    - exact (proj2 (unchanged _ _ _ _ _ _ eq y) p). }
  pose proof (stable _ _ _ _ eq x). pose proof (stable _ _ _ _ eq y).
  destruct r;cbn [tells] in *;tauto.
Qed.

Lemma must_cover g a b us (disjoint:forall h,agrees g h us -> ~meeting h a b) : full g a b us.
Proof.
  set (h:=fill g us (via a [b])).
  pose proof (disjoint h (present _ _ _)) as diff.
  assert (ca:covers h a us).
  { intros z p. destruct (in_dec Nat.eq_dec z us);[assumption|exfalso].
    apply diff. exists b. split;[apply (step _ _ _ _ p)|exists [];apply here].
    unfold h,fill. destruct (in_dec Nat.eq_dec z us);[contradiction|cbn;auto]. }
  assert (cb:covers h b us).
  { intros z p. destruct (in_dec Nat.eq_dec z us);[assumption|exfalso].
    apply diff. exists a. split;[exists [];apply here|apply (step _ _ _ _ p)].
    unfold h,fill. destruct (in_dec Nat.eq_dec z us);[contradiction|cbn;auto]. }
  assert (eq:agrees h g us) by (intros x mem;symmetry;apply present,mem).
  split;[exact (still _ _ _ _ eq ca)|exact (still _ _ _ _ eq cb)].
Qed.

Theorem yes g m a b us :
    forces g m a b us accepted <-> tells g m a b accepted /\ full g a b us.
Proof.
  split;[intro p;split;[apply (actual _ _ _ _ _ _ p)|]|intros [r f];apply (locked _ _ _ _ _ _ f r)].
  apply must_cover. intros h e. exact (proj1 (proj2 (p h e))).
Qed.

Theorem undecided g m a b us :
    forces g m a b us unknown <-> tells g m a b unknown /\ full g a b us.
Proof.
  split;[intro p;split;[apply (actual _ _ _ _ _ _ p)|]|intros [r f];apply (locked _ _ _ _ _ _ f r)].
  apply must_cover. intros h e. exact (proj1 (proj2 (p h e))).
Qed.
