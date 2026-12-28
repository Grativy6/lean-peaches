From Stdlib Require Import Arith List Bool Lia.
Require Import Pulse Openings Quota Walk Weave.
Import ListNotations.

Definition evenPlan k:Plan:=
 map(fun i=>walk (2*k-1)(zig k i))(seq 0 k).
Definition oddPlan k:Plan:=
 walk k (seam k)::map(fun i=>walk(2*k)(loop k i))(seq 0 k).
Definition schedule n:=if n mod 2=?0 then evenPlan(n/2)else oddPlan(n/2).
Definition sharp n S:=
 permitted n S /\ covers n S /\ length S=needed n /\ total S=bill n.

Lemma located n m f S i j (valid:simple n m f)(mem:In(walk m f)S)(a:adjacent m i j f):
 seen i j(allTests S).
Proof.
 destruct a as [t [ht eq]]. pose proof(liftEdge _ _ _ _ mem (edgeOf _ _ _ _ valid ht))as both.
 destruct eq as [[l r]|[l r]];rewrite l,r in both;[exact both|now apply flip].
Qed.
Lemma allOrders n S (hit:forall i j,i<j->j<n->seen i j(allTests S)):covers n S.
Proof.
 intros x y hx hy ne. destruct(lt_dec x y)as [lt|ge].
 - exact(proj1(hit x y lt hy)).
 - exact(proj2(hit y x ltac:(lia)hx)).
Qed.

Lemma evenCost k:k*(5*(2*k-1)+1)=bill(2*k).
Proof.
 unfold bill,needed. pose proof(parity(5*(2*k*(2*k-1))+1)).
 pose proof(parity(2*k+1)). nia.
Qed.
Lemma oddCost k:(5*k+1)+k*(5*(2*k)+1)=bill(2*k+1).
Proof.
 unfold bill,needed. pose proof(parity(5*((2*k+1)*(2*k+1-1))+1)).
 pose proof(parity(2*k+1+1)). nia.
Qed.

Theorem evenSharp k:sharp (2*k)(evenPlan k).
Proof.
 split.
 - intros s hs. apply in_map_iff in hs. destruct hs as [i [<- hi]].
   apply in_seq in hi. apply legalWalk,zigFit. lia.
 - split.
   + apply allOrders. intros u v lt hi. destruct(locate _ _ _ lt hi)as [i [li e]].
     refine(located _ _ _ _ _ _ (zigFit _ _ li) _ e). unfold evenPlan.
     apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
   + split.
     * unfold evenPlan,needed. rewrite length_map,length_seq. pose proof(parity(2*k+1)). lia.
     * unfold evenPlan. rewrite times. apply evenCost.
Qed.
Theorem oddSharp k (pos:0<k):sharp (2*k+1)(oddPlan k).
Proof.
 split.
 - intros s [<-|mem].
   + apply legalWalk,seamFit. exact pos.
   + apply in_map_iff in mem. destruct mem as [i [<- hi]]. apply in_seq in hi.
     apply legalWalk,loopFit. lia.
 - split.
   + apply allOrders. intros u v lt hi.
     destruct(oddLocate _ _ _ lt hi)as [tail|[i [li e]]].
     * refine(located _ _ _ _ _ _ (seamFit _ pos) _ tail). now left.
     * refine(located _ _ _ _ _ _ (loopFit _ _ li) _ e). right.
       apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
   + split.
     * unfold oddPlan,needed. cbn [length]. rewrite length_map,length_seq.
       pose proof(parity(2*k+1+1)). lia.
     * unfold oddPlan. cbn [total]. rewrite sizeWalk,times. apply oddCost.
Qed.
Theorem designed n (size:2<=n):sharp n(schedule n).
Proof.
 unfold schedule. pose proof(parity n). destruct(Nat.eqb_spec(n mod 2)0).
 - pose proof(evenSharp(n/2))as h. replace(2*(n/2))with n in h by lia. exact h.
 - pose proof(oddSharp(n/2)ltac:(lia))as h. replace(2*(n/2)+1)with n in h by lia. exact h.
Qed.
Definition possible n episodes offers:=
 exists S,permitted n S /\ learns n S /\ length S<=episodes /\ total S<=offers.
Definition detectable n episodes offers:=
 exists S,permitted n S /\ detects n S /\ length S<=episodes /\ total S<=offers.

Theorem price n episodes offers (size:2<=n):
 possible n episodes offers<->needed n<=episodes /\ bill n<=offers.
Proof.
 split.
 - intros [s [ok [unique [r t]]]].
   pose proof(lower _ _ size ok (proj1(proj1(complete _ _ (available _ _ ok)))unique)). lia.
 - intros [r t]. destruct(designed n size)as [ok [cover [l e]]].
   exists(schedule n). split;[assumption|]. split;[|lia].
   exact(proj2(proj1(complete _ _ (available _ _ ok)))cover).
Qed.
Theorem samePrice n episodes offers:detectable n episodes offers<->possible n episodes offers.
Proof.
 split.
 - intros [s [ok [u [r t]]]]. destruct(complete _ _ (available _ _ ok))as [l d].
   exists s. split;[assumption|]. split;[apply l,d;assumption|lia].
 - intros [s [ok [u [r t]]]]. exists s. split;[assumption|].
   split;[intros p;apply u|lia].
Qed.
