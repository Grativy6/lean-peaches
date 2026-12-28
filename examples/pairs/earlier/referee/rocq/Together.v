From Stdlib Require Import Arith Bool Lia List.
Require Import Ballots Thumb Causes Reports Price Disclose.
Import ListNotations.
Definition common k z v :=
 exists u,Restores z v u /\ votes true u+spent z<=k /\ votes false u+spent z<=k.
Definition sameWorld k s m v :=
 exists z,allowed (blanks v) k s m z /\ common k z v.
Definition replies v := votes true v+votes false v.
Definition masks := masked.

Theorem choose_yes z v q : length z=blanks v -> q<=masks z ->
 exists u,Restores z v u /\ votes true u=votes true v+q.
Proof.
 revert z q. unfold masks. induction v as [|[x|] v IH];intros z q E D.
 - destruct z;[|discriminate]. exists [];split;[constructor|cbn in *;lia].
 - destruct (IH z q E D) as [u [R V]]. exists (Some x::u).
   split;[constructor;auto|destruct x;cbn;lia].
 - destruct z as [|c z];[discriminate|]. cbn in E. destruct c.
   + destruct (IH z q ltac:(lia) D) as [u [R V]]. exists (None::u);split;[apply Causes.refuse|];auto.
   + destruct (IH z q ltac:(lia) D) as [u [R V]]. exists (None::u);split;[apply Causes.wait|];auto.
   + cbn in D. destruct q as [|q].
     * destruct (IH z 0 ltac:(lia) ltac:(lia)) as [u [R V]].
       exists (Some false::u);split;[apply hide_vote|];auto.
     * destruct (IH z q ltac:(lia) ltac:(lia)) as [u [R V]].
       exists (Some true::u);split;[apply hide_vote;auto|cbn;lia].
Qed.
Lemma total z v u : Restores z v u -> replies u=replies v+masks z.
Proof.
 intro R. unfold replies,masks. induction R;try destruct x;cbn in *;lia.
Qed.
Theorem common_iff k z v : length z=blanks v ->
 (common k z v <-> truth k z v true /\ truth k z v false /\
    replies v+masks z+2*spent z<=2*k).
Proof.
 intro E. split.
 - intros [u [R [A B]]]. pose proof (total _ _ _ R). unfold replies in *.
   split;[exists u;auto|]. split;[exists u;auto|lia].
 - rewrite !truth_iff by auto. intros [Y [N T]]. cbn [negb] in Y,N.
   destruct (choose_yes z v (votes false v+masks z+spent z-k) E ltac:(lia)) as [u [R H]].
   pose proof (total _ _ _ R). unfold replies in *. exists u;split;[assumption|lia].
Qed.

Theorem paid k s m v : sameWorld k s m v <->
 Thumb.Fits true k s m v /\ Thumb.Fits false k s m v /\
 replies v+(blanks v-s)+low (blanks v) s m<=2*k.
Proof.
 split.
 - intros [z [Z C]]. apply (common_iff _ _ _ (proj1 Z)) in C as [A [B T]].
   rewrite <-!erase_causes. split;[exists z;auto|]. split;[exists z;auto|].
   pose proof (limits _ _ _ _ _ Z). pose proof (amount z). unfold masks in T. unfold allowed in Z. lia.
 - rewrite !Thumb.fits_iff. intros [Y [N T]].
   set (r:=low (blanks v) s m).
   destruct (prepare (blanks v) k s m r ltac:(unfold r;lia) ltac:(unfold r,low,high;lia)) as [A B].
   exists (prepared (blanks v) s m r). split;[auto|].
   pose proof (proj1 A) as Z. rewrite common_iff,!truth_iff by auto. rewrite B.
   assert (L:masks (prepared (blanks v) s m r)=blanks v-r-s)
     by (apply (proj2 (proj2 (costs _ _ _)))).
   rewrite L. unfold r,low in *. lia.
Qed.
