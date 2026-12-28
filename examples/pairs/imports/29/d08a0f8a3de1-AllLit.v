From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import VoteOverlap Paths Middle LampDesk.
Import ListNotations.

Lemma constant d c : mass d (fun _=>c) = 2^d*c.
Proof.
  revert c. induction d;intros;[cbn;lia|].
  cbn [mass]. rewrite IHd,Nat.pow_succ_r by lia;nia.
Qed.
Lemma smaller d (f g:mask->nat) :
  (forall x,length x=d -> f x<=g x) ->
  f (repeat false d)<g (repeat false d) -> mass d f<mass d g.
Proof.
  revert f g. induction d;intros f g H S;[easy|]. cbn [mass]. apply IHd.
  - intros x L. apply Nat.add_le_mono;apply H;cbn;lia.
  - cbn [repeat] in S. specialize (H (true::repeat false d) ltac:(cbn;rewrite repeat_length;easy)). lia.
Qed.
Lemma blank d : wt (repeat false d)=0.
Proof. induction d;cbn;auto. Qed.
Theorem full_iff d q : 0<q -> (allows (2^d) d q <-> d<=q).
Proof.
  intro P. rewrite capacity by easy. unfold seats.
  pose proof (Nat.div_mod (d+1-q) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (d+1-q) 2 ltac:(lia)).
  pose proof (constant d 1) as R. rewrite Nat.mul_1_r in R.
  split.
  - intro A. destruct (le_dec d q);[easy|].
    assert (F : forall x,length x=d -> light d q x<=1).
    { intros. unfold light. destruct andb;lia. }
    assert (Z : light d q (repeat false d)<1).
    { unfold light,low. rewrite blank. destruct (Nat.leb_spec ((d+1-q)/2) 0);[lia|cbn;lia]. }
    pose proof (smaller d (light d q) (fun _=>1) F Z);lia.
  - intro Hq. rewrite <-R. apply Nat.eq_le_incl,mass_ext.
    intros x L. symmetry. apply active. unfold layer,low. pose proof (full x);lia.
Qed.
