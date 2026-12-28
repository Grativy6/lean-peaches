import Splice
namespace Leader
open TwoDesks
def allN (p : Nat → Prop) := ∀ n,p n
def allC (p : Code → Prop) := ∀ c,p c
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def iffP (a b : Prop) := a ↔ b
def deny (p : Prop) := ¬p
def ltN (a b : Nat) := a<b
def leN (a b : Nat) := a≤b
def eqN (a b : Nat) := a=b
def add (a b : Nat) := a+b
def sub (a b : Nat) := a-b
def mul (a b : Nat) := a*b
def quotient (a b : Nat) := a/b
def remainder (a b : Nat) := a%b
def solvable (n k t : Nat) := OpenDraw.Solvable (OpenDraw.draws n k t) t
def step := OpenDraw.dist
def canReview := BlindReview.CanReview
def secondNeed := BlindReview.minimum

def PublicLaw : Prop :=
allN (fun n =>
  implies (leN 3 n)
  (iffP (solvable n 1 1) (leN 5 n)))
def ReviewLaw : Prop :=
allN (fun n => allN (fun r => allN (fun u => allN (fun v =>
  implies (leN 2 r)
  (implies (leN r n)
  (iffP (canReview n r u v) (both (leN (secondNeed n r) u) (leN (secondNeed n r) v))))))))
def UnmarkedLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (solvable n k t) (ltN (mul 2 (add k t)) n))))))
def BoardsLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun i => allN (fun j =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (implies (ltN i n)
  (implies (ltN j n)
  (iffP (clash n k t i j) (both (ltN 0 (step n i j))
    (both (leN (step n i j) (add k t))
    (both (ltN 0 (step n j i))
    (leN (step n j i) (add k t))))))))))))))
def VoteLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allC (fun a =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (vote n k t a) (tight n (sub n (add k t)) a)))))))
def SeatLaw : Prop :=
allN (fun n => allN (fun r => allC (fun b =>
  implies (leN r n)
  (iffP (seating n r b) (apart n (sub (add n 1) r) b)))))
def OppositeLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun i => allN (fun j =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (implies (ltN i j)
  (implies (ltN j n)
  (iffP (clash n k t i j) (deny (mismatch n (add (add k t) 1) i j)))))))))))
def JointLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allC (fun a => allC (fun b =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (implies (vote n k t a)
  (implies (seating n (add (add k t) 1) b)
  (separates n a b)))))))))
def SharedLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allC (fun a =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (both (vote n k t a) (seating n (add (add k t) 1) a)) (separates n a a)))))))
def BudgetLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun m =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (offer n k t m) (leN n (mul m (width n (sub n (add k t)))))))))))
def MinimumLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun m =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (offer n k t m) (leN (charge n (sub n (add k t))) m)))))))
def PrivacyLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun m => allN (fun w =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (implies (ltN 0 m)
  (implies (ltN 0 w)
  (iffP (privateVote n k t m w) (both (leN n (mul m (width n (sub n (add k t))))) (leN (mul m w) n)))))))))))
def BalancedLaw : Prop :=
allN (fun n => allN (fun m => allN (fun w =>
  implies (ltN 0 m)
  (implies (leN (mul m w) n)
  (roomFor n m w (even n m))))))
def RequiredLaw : Prop :=
allN (fun n => allN (fun k => allN (fun t => allN (fun m => allN (fun u => allN (fun v =>
  implies (ltN (add k t) n)
  (implies (ltN 0 k)
  (iffP (both (offer n k t m) (canReview n (add (add k t) 1) u v)) (twoPrices n (add (add k t) 1) m u v)))))))))
def RectangleLaw : Prop :=
allN (fun n => allN (fun h =>
  implies (ltN 0 h)
  (implies (leN h n)
  (iffP (full n h) (either (ltN n (mul 2 h)) (eqN (remainder n h) 0))))))
def FourLaw : Prop :=
both (vote 4 1 1 band)
    (both (deny (vote 4 1 1 stripe))
    (both (seating 4 3 stripe)
    (deny (seating 4 3 band))))
def SpliceLaw : Prop :=
both (eqN (band 0) (band 1))
    (both (eqN (stripe 3) (stripe 1))
    (both (ltN 0 1)
    (ltN 1 3)))
def CapacityLaw : Prop :=
allN (fun n => allN (fun h => allC (fun a =>
  implies (ltN 0 h)
  (implies (tight n h a)
  (bounded n (width n h) a)))))
def FollowersLaw : Prop :=
allN (fun n => allN (fun h => allC (fun b =>
  implies (ltN 0 h)
  (implies (leN h n)
  (implies (apart n h b)
  (bounded n (quotient n h) b))))))
def SingleLaw : Prop :=
allN (fun n => allN (fun d => allC (fun c =>
  implies (leN 2 d)
  (implies (small n (add (quotient (sub n 1) d) 1) c)
  (implies (bounded n d c)
  (onlyOne n c))))))
def ThirdLaw : Prop :=
allN (fun n => allC (fun a => allC (fun b => allN (fun i =>
  implies (separates n a b)
  (implies (ltN i n)
  (iffP (third n a b i) (both (deny (lone n a i)) (deny (lone n b i)))))))))
def RiskLaw : Prop :=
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

theorem public_law : PublicLaw := by
  exact OpenDraw.five_names_iff
theorem review_law : ReviewLaw := by
  intro _ _ _ _; exact BlindReview.review_iff
theorem unmarked_law : UnmarkedLaw := by
  exact OpenDraw.circle_iff
theorem boards_law : BoardsLaw := by
  intro _ _ _ _ _; exact TwoDesks.crossed
theorem vote_law : VoteLaw := by
  intro _ _ _ _; exact TwoDesks.vote_iff
theorem seat_law : SeatLaw := by
  intro _ _ _; exact TwoDesks.seating_iff
theorem opposite_law : OppositeLaw := by
  intro _ _ _ _ _; exact TwoDesks.opposite
theorem joint_law : JointLaw := by
  intro _ _ _ _ _; exact TwoDesks.joint
theorem shared_law : SharedLaw := by
  intro _ _ _ _; exact TwoDesks.shared
theorem budget_law : BudgetLaw := by
  intro _ _ _ _; exact TwoDesks.vote_price
theorem minimum_law : MinimumLaw := by
  intro _ _ _ _; exact TwoDesks.vote_min
theorem privacy_law : PrivacyLaw := by
  intro _ _ _ _ _; exact TwoDesks.privacy_iff
theorem balanced_law : BalancedLaw := by
  intro _ _ _; exact TwoDesks.room_even
theorem required_law : RequiredLaw := by
  intro _ _ _ _ _ _; exact TwoDesks.required
theorem rectangle_law : RectangleLaw := by
  intro _ _; exact TwoDesks.rectangle
theorem four_law : FourLaw := by
  exact TwoDesks.four
theorem splice_law : SpliceLaw := by
  exact ⟨rfl,rfl,by unfold ltN; decide,by unfold ltN; decide⟩
theorem capacity_law : CapacityLaw := by
  intro _ _ _; exact TwoDesks.ballot_capacity
theorem followers_law : FollowersLaw := by
  intro _ _ _; exact TwoDesks.seat_capacity
theorem single_law : SingleLaw := by
  intro _ _ _; exact TwoDesks.one_max
theorem third_law : ThirdLaw := by
  intro _ _ _ _; exact TwoDesks.third_iff
theorem risk_law : RiskLaw := by
  intro _ _ _ _ _; exact TwoDesks.unavoidable
end Leader
