From Stdlib Require Import ZArith Reals Lra Lia Classical_Prop List PeanoNat.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour Bump FineWindows OneAway Survival FineRates NewClock FourKnots FourByThree OneFaded SpareWall ReservePrice ThreeBudgets BadValue.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).

Definition PrintAt (n:nat) (p d:Q) (w:K) (z:option Z) :=
 match z with
 | None=>~ exists t, Hit p d w t
 | Some i=>exists t,Hit p d w t /\ Seen i (2*10^n*t)
 end.
Definition Overlap (n:nat) (u p d:Q) (w:K) :=
    Intersects (PrintAt n u base) (PrintAt n p d) w.
Definition SamePacket (n a b:nat) (x y:list K) (p q d:Q) :=
    exists i j k l:nat, (i+k<=a)%nat /\ (j+l<=b)%nat /\
    SharedWord (PrintAt n originX base) (PrintAt n p d) x i j /\
    SharedWord (PrintAt n originY base) (PrintAt n q d) y k l.
Definition Protected (n a b:nat) (x y:list K) :=
    forall p q d,Allowed p q d -> SamePacket n a b x y p q d -> Hyper p q d.
Definition CanSend (n a b t:nat) :=
    exists x y:list K, LegalMenu x y /\ Protected n a b x y /\ (length x+length y<=t)%nat.

Theorem response_law (n:nat) (p d:Q) (w:K) : exists z,PrintAt n p d w z.
Proof.
 destruct (classic (exists t,Hit p d w t)) as [[t v]|no].
 - exists (Some (up (10^n*t - 1/2))). simpl. exists t. split;[assumption|].
   destruct (archimed (10^n*t-1/2)) as [a b]. unfold Seen. split;lra.
 - exists None. exact no.
Qed.

Theorem same_law (n:nat) (u p d:Q) (w:K) (real:Agrees n u u base w) :
    Overlap n u p d w <-> Agrees n u p d w.
Proof.
 split.
 - intros [[z|] [h k]].
   + destruct h as [s [f b]]. destruct k as [t [r g]]. exists s,t. split;[assumption|]. split;[assumption|].
     exists z;auto.
   + destruct real as [t [s [v _]]]. elim (h (ex_intro _ t v)).
 - intros [s [t [h [k [z [m g]]]]]]. exists (Some z). simpl;split.
   + exists s;auto.
   + exists t;auto.
Qed.

Theorem across_law (n:nat) (xs:list K) (p d:Q) (live:forall w, In w xs -> XWall w) :
   (forall w, In w xs -> Overlap n originX p d w) <-> RecordX n (owns xs) p d.
Proof.
 pose proof (proj1 (AllFour.all_law n (fun _=>True) (fun _=>True) _ _ _ (complete_law n))) as a.
 split.
 - intros h w k. exact (proj1 (same_law n _ p d w (a _ (conj (proj1 k) I))) (h w (proj2 k))).
 - intros h w k. exact (proj2 (same_law n _ p d w (a _ (conj (live w k) I))) (h w (conj (live w k) k))).
Qed.

Theorem height_law (n:nat) (ys:list K) (q d:Q) (live:forall w,In w ys->YWall w):
   (forall w, In w ys-> Overlap n originY q d w) <-> RecordY n (owns ys) q d.
Proof.
 destruct (original_law n) as [a [b [c e]]].
 unfold RecordY,owns. rewrite <-(same_law _ _ q d _ a),<-(same_law _ _ q d _ b),<-(same_law _ _ q d _ c),<-(same_law _ _ q d _ e).
 split. intro h. repeat split;intros;apply h;assumption.
 intros [ha [hb [hc he]]] w h. destruct (live w h) as [r|[r|[r|r]]];subst w;auto.
Qed.
Open Scope nat_scope.

Theorem split_law (x y a b:nat) (ok:x+y<=a+b):
   exists i j k l:nat, i+k<=a /\ j+l<=b /\ x<=i+j /\ y<=k+l.
Proof.
  exists (Nat.min x a),(x-a),(a-Nat.min x a),(b-(x-a)). lia.
Qed.

Theorem robust_law (n a b:nat) (x y:list K) (live:LegalMenu x y):
    Protected n a b x y <-> Holds n (a+b) x y.
Proof.
 destruct live as [ax ay]. split.
 - intros protect u v sx sy len p q d ok xs ys.
   pose proof (counts sx). pose proof (counts sy).
   destruct (split_law (length x-length u) (length y-length v) a b (ltac:(lia))) as [i [j [k [l [fa [fb [fx fy]]]]]]].
   apply (protect p q d ok). exists i,j,k,l. split;[exact fa|]. split;[exact fb|]. split.
   + apply (recover_law (response_law _ _ _) (response_law _ _ _)).
     exists u. split;[assumption|]. split;[lia|].
     exact (proj2 (across_law n u p d (fun w h => ax w (carried sx w h))) xs).
   + apply (recover_law (response_law _ _ _) (response_law _ _ _)).
     exists v. split;[assumption|]. split;[lia|].
     exact (proj2 (height_law n v q d (fun w h => ay w (carried sy w h))) ys).
 - intros hold p q d ok [i [j [k [l [fa [fb [xs ys]]]]]]].
   destruct (intersection_law _ _ _ xs) as [u [sx [px hx]]].
   destruct (intersection_law _ _ _ ys) as [v [sy [py hy]]].
   apply (hold u v sx sy (ltac:(lia)) p q d ok).
   + exact (proj1 (across_law n u p d (fun w h => ax w (carried sx w h))) hx).
   + exact (proj1 (height_law n v q d (fun w h => ay w (carried sy w h))) hy).
Qed.

Theorem price_law (n a b t:nat) (small:a+b<=2):
   CanSend n a b t <-> 8<=n /\ cheapest n (a+b)<=t.
Proof.
 rewrite <-(budget_law _ _ _ small). split.
 - intros [x [y [live [h v]]]]. exists x,y. exact (conj live (conj (proj1 (robust_law _ _ _ _ _ live) h) v)).
 - intros [x [y [live [h v]]]]. exists x,y. exact (conj live (conj (proj2 (robust_law _ _ _ _ _ live) h) v)).
Qed.

Theorem hidden_law (n t:nat) :
    CanSend n 1 1 t <-> 8<=n /\ (if le_dec n 11 then 17 else 13) <= t.
Proof. rewrite (price_law n 1 1 t (ltac:(lia))). unfold cheapest.
 destruct (le_dec n 11);simpl;tauto.
Qed.

Theorem one_each_law (n:nat) (x y:list K) (live:LegalMenu x y) (nd:NoDup y) :
   ~Protected n 1 1 x y.
Proof. intro h. exact (no_repeat_law nd (proj1 (robust_law _ _ _ _ _ live) h)). Qed.
