From Stdlib Require Import Arith Bool Lia List.
Require Import Ballots.
Import ListNotations.

Definition Original b k s u:=exists r d, r+d=blanks u /\ votes (negb b) u+r<=k /\ d<=s.
Inductive Covers :nat->Board->Board->Prop :=
| nil_c : Covers 0 [] []
| keep t u v x : Covers t u v -> Covers t (x::u) (x::v)
| hide t u v x : Covers t u v -> Covers (S t) (Some x::u) (None::v).
Definition Fits b k s m v:=exists t u,t<=m /\ Original b k s u /\ Covers t u v.
Lemma effect t u v b : Covers t u v ->
 blanks v=blanks u+t /\ votes b v<=votes b u.
Proof.
 intro C. induction C;[cbn;lia|destruct x as [[|]|],b;cbn in *;lia|destruct x,b;cbn in *;lia].
Qed.
Lemma restore b v t : t<=blanks v -> exists u,Covers t u v /\ votes (negb b) u=votes (negb b) v.
Proof.
 revert t. induction v as [|[x|] v IH];intros t T.
 - cbn in T. replace t with 0 by lia. exists [];split;[constructor|reflexivity].
 - destruct (IH t T) as [u [C V]]. exists (Some x::u). split;[apply keep;auto|cbn;rewrite V;auto].
 - cbn in T. destruct t as [|t].
   + destruct (IH 0 ltac:(lia)) as [u [C V]]. exists (None::u);split;[apply keep;auto|exact V].
   + destruct (IH t ltac:(lia)) as [u [C V]]. exists (Some b::u);split;[apply hide;auto|destruct b;exact V].
Qed.
Theorem fits_iff b k s m v :
 Fits b k s m v <-> votes (negb b) v+(blanks v-(s+m))<=k.
Proof.
 split.
 - intros [t [u [T [[r [d [E [R D]]]] C]]]]. pose proof (effect _ _ _ (negb b) C). lia.
 - intro A. set (t:=Nat.min m (blanks v)).
   destruct (restore b v t ltac:(unfold t;lia)) as [u [C V]].
   pose proof (effect _ _ _ (negb b) C).
   exists t,u. split;[unfold t;lia|]. split;[|exact C].
   exists (blanks u-s),(Nat.min s (blanks u)). unfold t in *;lia.
Qed.
Theorem council_iff b k s m v :
 Fits b k s m v <-> Possible b k (s+m) v.
Proof. rewrite fits_iff,possible_iff;tauto. Qed.
Theorem deadline_iff b k s m v :
 Fits b k s m v <-> Ballots.Fits b k (s+m) v.
Proof. rewrite fits_iff,Ballots.fits_iff;tauto. Qed.

Definition size n (v:Board) := length v=n.
Definition slice n w (v:Board) := size n v /\ blanks v=w.
Definition Correct (scope:Board->Prop) k s m (f:Board->bool) :=
 forall v,scope v -> forall b,Fits b k s m v -> f v=b.
Definition AtDeadline (scope:Board->Prop) k s (f:Board->bool) :=
 forall v,scope v -> forall b,Ballots.Fits b k s v -> f v=b.

Lemma can_decide (scope:Board->Prop) k s m :
 (exists f,Correct scope k s m f) <->
 forall v,scope v -> (votes true v+(blanks v-(s+m))>k \/ votes false v+(blanks v-(s+m))>k).
Proof.
 split.
 - intros [f H] v V.
   destruct (le_lt_dec (votes true v+(blanks v-(s+m))) k),
            (le_lt_dec (votes false v+(blanks v-(s+m))) k); try lia.
   pose proof (H v V false (proj2 (fits_iff false k s m v) l)).
   pose proof (H v V true (proj2 (fits_iff true k s m v) l0)). congruence.
 - intro H. exists majority. intros v V b B. apply fits_iff in B. specialize (H v V).
   unfold majority. destruct b;cbn [negb] in *;[apply Nat.ltb_lt|apply Nat.ltb_ge];lia.
Qed.
Theorem fixed_iff n k s m w : w<=n ->
 ((exists f,Correct (slice n w) k s m f) <-> 2*k<n-w+2*(w-(s+m))).
Proof.
 intro W. rewrite can_decide. split.
 - intro H. set (y:=(n-w)/2). set (z:=n-w-y).
   pose proof (Nat.div_mod (n-w) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (n-w) 2 ltac:(lia)).
   destruct (tallies y z w) as [Y [Z [U L]]].
   assert (D:slice n w (panel y z w)) by (unfold slice,size;unfold z,y in *;lia).
   specialize (H _ D). rewrite Y,Z,U in H. unfold z,y in *. lia.
 - intros gap v [L B]. unfold size in L. pose proof (tally v). lia.
Qed.
Theorem slice_iff n w k s m : w<=n ->
 ((exists f,Correct (slice n w) k s m f) <-> 2*k<n-w+2*(w-(s+m))).
Proof. exact (fixed_iff n k s m w). Qed.
Theorem one_blank_is_hardest w : w<=3 ->
 ((exists g,AtDeadline (slice 5 w) 2 1 g) <-> w<>1).
Proof.
 intro H.
 assert (E:forall g,AtDeadline (slice 5 w) 2 1 g <-> Correct (slice 5 w) 2 1 0 g).
 { intro g. unfold AtDeadline,Correct. split;intros e v V b B;apply (e v V).
   - exact (proj1 (deadline_iff b 2 1 0 v) B).
   - exact (proj2 (deadline_iff b 2 1 0 v) B). }
 assert (D:(exists g,AtDeadline (slice 5 w) 2 1 g) <-> (exists g,Correct (slice 5 w) 2 1 0 g)).
 { split;intros [g G]; exists g;apply E;auto. }
 rewrite D,fixed_iff by lia. lia.
Qed.
Theorem thumb_iff n k s m : (exists f,Correct (size n) k s m f) <-> 2*k+s+m<n.
Proof.
 split.
 - intros [f H]. set (w:=Nat.min n (s+m)).
   assert (S:Correct (slice n w) k s m f) by (intros v [V _];now apply H).
   pose proof (proj1 (fixed_iff n k s m w ltac:(unfold w;lia)) (ex_intro _ f S)).
   unfold w in *. lia.
 - intro G. apply can_decide. intros v V. unfold size in V. pose proof (tally v). lia.
Qed.
