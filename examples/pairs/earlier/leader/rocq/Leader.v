From Stdlib Require Import Arith Bool.
Require Import BlindReview Draw Price Balance Cross Limit Splice.
Definition allN (p:nat->Prop) := forall n,p n.
Definition allC (p:Code->Prop) := forall c,p c.
Definition implies (a b:Prop) := a->b.
Definition both (a b:Prop) := a /\ b.
Definition either (a b:Prop) := a \/ b.
Definition iffP (a b:Prop) := a<->b.
Definition deny (p:Prop) := ~p.
Definition ltN (a b:nat) := a<b.
Definition leN (a b:nat) := a<=b.
Definition eqN (a b:nat) := a=b.
Definition add := Nat.add.
Definition sub := Nat.sub.
Definition mul := Nat.mul.
Definition quotient := Nat.div.
Definition remainder := Nat.modulo.
Definition step := Draw.dist.
Definition canReview := BlindReview.Protocol.
Definition secondNeed := BlindReview.minimum.

Definition PublicLaw : Prop :=
allN (fun n =>
  implies (leN 3 n)
  (iffP (solvable n 1 1) (leN 5 n)))
.
Definition ReviewLaw : Prop :=
allN (fun n => allN (fun r => allN (fun u => allN (fun v =>
  implies (leN 2 r)
  (implies (leN r n)
  (iffP (canReview n r u v) (both (leN (secondNeed n r) u) (leN (secondNeed n r) v))))))))
.
Definition UnmarkedLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (solvable n k t) (ltN (mul 2 (add k t)) n))))))
.
Definition BoardsLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun i => allN (fun j =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (implies (ltN i n)
  (implies (ltN j n)
  (iffP (clash n k t i j) (both (ltN 0 (step n i j))
    (both (leN (step n i j) (add k t))
    (both (ltN 0 (step n j i))
    (leN (step n j i) (add k t))))))))))))))
.
Definition VoteLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allC (fun a =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (vote n k t a) (tight n (sub n (add k t)) a)))))))
.
Definition SeatLaw : Prop :=
allN (fun n => allN (fun r => allC (fun b =>
  implies (leN r n)
  (iffP (seating n r b) (apart n (sub (add n 1) r) b)))))
.
Definition OppositeLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun i => allN (fun j =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (implies (ltN i j)
  (implies (ltN j n)
  (iffP (clash n k t i j) (deny (mismatch n (add (add k t) 1) i j)))))))))))
.
Definition JointLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allC (fun a => allC (fun b =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (implies (vote n k t a)
  (implies (seating n (add (add k t) 1) b)
  (separates n a b)))))))))
.
Definition SharedLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allC (fun a =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (both (vote n k t a) (seating n (add (add k t) 1) a)) (separates n a a)))))))
.
Definition BudgetLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun m =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (offer n k t m) (leN n (mul m (width n (sub n (add k t)))))))))))
.
Definition MinimumLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun m =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (offer n k t m) (leN (charge n (sub n (add k t))) m)))))))
.
Definition PrivacyLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun m => allN (fun w =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (implies (ltN 0 m)
  (implies (ltN 0 w)
  (iffP (privateVote n k t m w) (both (leN n (mul m (width n (sub n (add k t))))) (leN (mul m w) n)))))))))))
.
Definition BalancedLaw : Prop :=
allN (fun n => allN (fun m => allN (fun w =>
  implies (ltN 0 m)
  (implies (leN (mul m w) n)
  (roomFor n m w (even n m))))))
.
Definition RequiredLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun m => allN (fun u => allN (fun v =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (both (offer n k t m) (canReview n (add (add k t) 1) u v)) (twoPrices n (add (add k t) 1) m u v)))))))))
.
Definition RectangleLaw : Prop :=
allN (fun n => allN (fun h =>
  implies (ltN 0 h)
  (implies (leN h n)
  (iffP (full n h) (either (ltN n (mul 2 h)) (eqN (remainder n h) 0))))))
.
Definition FourLaw : Prop :=
both (vote 4 1 1 band)
    (both (deny (vote 4 1 1 stripe))
    (both (seating 4 3 stripe)
    (deny (seating 4 3 band))))
.
Definition SpliceLaw : Prop :=
both (eqN (band 0) (band 1))
    (both (eqN (stripe 3) (stripe 1))
    (both (ltN 0 1)
    (ltN 1 3)))
.
Definition CapacityLaw : Prop :=
allN (fun n => allN (fun h => allC (fun a =>
  implies (ltN 0 h)
  (implies (tight n h a)
  (bounded n (width n h) a)))))
.
Definition FollowersLaw : Prop :=
allN (fun n => allN (fun h => allC (fun b =>
  implies (ltN 0 h)
  (implies (leN h n)
  (implies (apart n h b)
  (bounded n (quotient n h) b))))))
.
Definition SingleLaw : Prop :=
allN (fun n => allN (fun d => allC (fun c =>
  implies (leN 2 d)
  (implies (small n (add (quotient (sub n 1) d) 1) c)
  (implies (bounded n d c)
  (onlyOne n c))))))
.
Definition ThirdLaw : Prop :=
allN (fun n => allC (fun a => allC (fun b => allN (fun i =>
  implies (separates n a b)
  (implies (ltN i n)
  (iffP (third n a b i) (both (deny (lone n a i)) (deny (lone n b i)))))))))
.
Definition RiskLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allC (fun a => allC (fun b =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (implies (leN 2 (sub n (add k t)))
  (implies (leN (mul 2 (sub n (add k t))) n)
  (implies (vote n k t a)
  (implies (seating n (add (add k t) 1) b)
  (implies (small n (charge n (sub n (add k t))) a)
  (implies (small n (secondNeed n (add (add k t) 1)) b)
  (risk n a b)))))))))))))
.

Theorem public_law : PublicLaw.
Proof. exact Draw.five_names_iff. Qed.
Theorem review_law : ReviewLaw.
Proof. exact BlindReview.minimum_iff. Qed.
Theorem unmarked_law : UnmarkedLaw.
Proof. exact Draw.circle_iff. Qed.
Theorem boards_law : BoardsLaw.
Proof. exact Draw.crossed. Qed.
Theorem vote_law : VoteLaw.
Proof. exact Draw.vote_iff. Qed.
Theorem seat_law : SeatLaw.
Proof. exact Draw.seating_iff. Qed.
Theorem opposite_law : OppositeLaw.
Proof. exact Cross.opposite. Qed.
Theorem joint_law : JointLaw.
Proof. exact Draw.joint. Qed.
Theorem shared_law : SharedLaw.
Proof. exact Draw.shared. Qed.
Theorem budget_law : BudgetLaw.
Proof. exact Price.vote_price. Qed.
Theorem minimum_law : MinimumLaw.
Proof. exact Price.vote_min. Qed.
Theorem privacy_law : PrivacyLaw.
Proof. exact Balance.privacy_iff. Qed.
Theorem balanced_law : BalancedLaw.
Proof. exact Balance.room_even. Qed.
Theorem required_law : RequiredLaw.
Proof. exact Cross.required. Qed.
Theorem rectangle_law : RectangleLaw.
Proof. exact Cross.rectangle. Qed.
Theorem four_law : FourLaw.
Proof. exact Cross.four. Qed.
Theorem splice_law : SpliceLaw.
Proof. unfold SpliceLaw,both,eqN,ltN;repeat split;auto with arith. Qed.
Theorem capacity_law : CapacityLaw.
Proof. exact Limit.ballot_capacity. Qed.
Theorem followers_law : FollowersLaw.
Proof. exact Limit.seat_capacity. Qed.
Theorem single_law : SingleLaw.
Proof. exact Splice.one_max. Qed.
Theorem third_law : ThirdLaw.
Proof. exact Splice.third_iff. Qed.
Theorem risk_law : RiskLaw.
Proof. exact Splice.unavoidable. Qed.
