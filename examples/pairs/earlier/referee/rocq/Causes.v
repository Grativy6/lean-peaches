From Stdlib Require Import Arith Bool List Lia.
Require Import Ballots Thumb.
Import ListNotations.
Inductive Cause:=refused | delayed | covered.
Definition Tags:=list Cause.
Fixpoint spent (z:Tags) :=match z with []=>0 | refused::u=>S (spent u) | _::u=>spent u end.
Fixpoint slow (z:Tags) :=match z with []=>0 | delayed::u=>S (slow u) | _::u=>slow u end.
Fixpoint masked (z:Tags) :=match z with []=>0 | covered::u=>S (masked u) | _::u=>masked u end.
Definition allowed w k s m z := length z=w /\ spent z<=k /\ slow z<=s /\ masked z<=m.
Definition low w s m:=w-(s+m).
Definition high w k:=Nat.min w k.
Definition sequence a d c:=repeat refused a++repeat delayed d++repeat covered c.
Definition prepared w s (_:nat) r:=sequence r (Nat.min s (w-r)) (w-r-s).

Inductive Restores : Tags -> Board -> Board -> Prop :=
| empty : Restores [] [] []
| visible z v u x : Restores z v u -> Restores z (Some x::v) (Some x::u)
| refuse z v u : Restores z v u -> Restores (refused::z) (None::v) (None::u)
| wait z v u : Restores z v u -> Restores (delayed::z) (None::v) (None::u)
| hide_vote z v u x : Restores z v u -> Restores (covered::z) (None::v) (Some x::u).
Definition truth k z v b := exists u,Restores z v u /\ votes (negb b) u+spent z<=k.

Lemma amount z : spent z+slow z+masked z=length z.
Proof. induction z as [|[ | |] z IH];cbn;lia. Qed.
Lemma limits w k s m z : allowed w k s m z -> low w s m <=spent z<=high w k.
Proof. unfold allowed,low,high. pose proof (amount z);lia. Qed.
Lemma costs a d c :
 spent (sequence a d c)=a /\ slow (sequence a d c)=d /\ masked (sequence a d c)=c.
Proof.
 unfold sequence. induction a;[|cbn in *;lia]. cbn.
 induction d;[|cbn in *;lia]. cbn. induction c;cbn in *;lia.
Qed.
Lemma prepare w k s m r : low w s m<=r -> r<=high w k ->
 allowed w k s m (prepared w s m r) /\ spent (prepared w s m r)=r.
Proof.
 unfold low,high,allowed,prepared.
 pose proof (costs r (Nat.min s (w-r)) (w-r-s)).
 pose proof (amount (sequence r (Nat.min s (w-r)) (w-r-s))). lia.
Qed.
Lemma recovers z v u : Restores z v u -> Covers (masked z) u v /\ blanks u=spent z+slow z.
Proof.
 intro H. induction H; cbn; split; try lia;
    [constructor|apply keep|apply keep|apply keep|apply hide];tauto.
Qed.
Lemma rebuild b z v : length z=blanks v ->
 exists u,Restores z v u /\ votes (negb b) u=votes (negb b) v.
Proof.
 revert z. induction v as [|[x|] v IH];intros z E.
 - destruct z;[exists [];split;[constructor|auto]|discriminate].
 - destruct (IH z E) as [u [R V]]. exists (Some x::u). split;[constructor;auto|cbn;rewrite V;auto].
 - destruct z as [|c z];[discriminate|]. cbn in E.
   destruct (IH z ltac:(lia)) as [u [R V]]. destruct c.
   + exists (None::u). split;[apply refuse|];auto.
   + exists (None::u). split;[apply wait|];auto.
   + exists (Some b::u). split;[apply hide_vote;auto|destruct b;exact V].
Qed.
Theorem truth_iff k z v b : length z=blanks v ->
 (truth k z v b <-> votes (negb b) v+spent z<=k).
Proof.
 intro E. split.
 - intros [u [R V]]. pose proof (effect _ _ _ (negb b) (proj1 (recovers _ _ _ R)));lia.
 - intro L. destruct (rebuild b z v E) as [u [R V]]. exists u;split;[auto|lia].
Qed.
Theorem erase_causes b k s m v :
 ((exists z,allowed (blanks v) k s m z /\ truth k z v b) <-> Thumb.Fits b k s m v).
Proof.
 rewrite Thumb.fits_iff. split.
 - intros [z [A T]]. apply (truth_iff _ _ _ _ (proj1 A)) in T.
   pose proof (limits _ _ _ _ _ A);unfold low in *;lia.
 - intro L. set (r:=low (blanks v) s m).
   destruct (prepare (blanks v) k s m r ltac:(unfold r;lia) ltac:(unfold r,low,high;lia)) as [A B].
   exists (prepared (blanks v) s m r). split;[auto|].
   apply truth_iff;[exact (proj1 A)|]. unfold r,low in *;lia.
Qed.
