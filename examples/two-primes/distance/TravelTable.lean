import CleanPeaches.Translation.FirstDifferent

/-! Two Green positions, an arbitrary nonempty finite Quiet list.
We count switches. Subtract the least crossing price from every leg.
The two excess prices of q measure its distances to left and right Green. -/

namespace PrimeWorkshop.Green

inductive Stop (Q : Type*) where
  | left
  | right
  | quiet (x : Q)

open Stop

structure Desk (Q : Type*) where
  base : ℕ
  leader : Q
  rest : List Q
  l : Q → ℕ
  r : Q → ℕ
  cheap : l leader = 0

namespace Desk
variable {Q : Type*} (D : Desk Q)

def rows := D.leader :: D.rest

def low (f : Q → ℕ) : List Q → ℕ
  | [] => f D.leader
  | q :: qs => min (f q) (low f qs)

def least (f : Q → ℕ) := D.low f D.rest

theorem low_iff (f : Q → ℕ) (qs : List Q) (b : ℕ) :
    D.low f qs ≤ b ↔ ∃ x ∈ D.leader :: qs, f x ≤ b := by
  induction qs with
  | nil => simp [low]
  | cons q qs h => simp [low,min_le_iff,h,or_left_comm]

theorem least_iff (f : Q → ℕ) (b : ℕ) :
    D.least f ≤ b ↔ ∃ x ∈ D.rows, f x ≤ b :=
  D.low_iff f D.rest b

theorem below (f : Q → ℕ) {q : Q} (mem : q ∈ D.rows) : D.least f ≤ f q :=
  (D.least_iff f _).mpr ⟨q,mem,le_rfl⟩

theorem attained (f : Q → ℕ) : ∃ q ∈ D.rows, f q = D.least f := by
  obtain ⟨q,h,le⟩ := (D.least_iff f _).mp le_rfl
  exact ⟨q,h,le_antisymm le (D.below f h)⟩

def rate := D.least D.r
def bridge := D.least fun q => D.r q + D.l q

/-- Additional cost to make n more changes of color from a specified stop. -/
def extra : ℕ → Stop Q → ℕ
  | 0, _ => 0
  | n+1, left => D.least fun q => D.l q + extra n (quiet q)
  | n+1, right => D.least fun q => D.r q + extra n (quiet q)
  | n+1, quiet q => min (D.l q + extra n left) (D.r q + extra n right)

/-- Choose the first Green freely. The initial crossing and n subsequent
switches together pay the base price n+1 times. -/
def start (x : Q) := min (D.l x) (D.r x)
def fare (n : ℕ) (x : Q) := (n+1)*D.base + D.start x + D.extra n (quiet x)

theorem free (n : ℕ) : D.extra n left = 0 ∧ D.extra n (quiet D.leader) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · rw [extra]
      apply Nat.eq_zero_of_le_zero
      exact (D.least_iff _ _).mpr ⟨D.leader,by simp [rows],by simp [D.cheap,ih.2]⟩
    · simp [extra,D.cheap,ih.1]

theorem leader_price (n : ℕ) : D.fare n D.leader = (n+1)*D.base := by
  simp only [fare,start,D.cheap,(D.free n).2,Nat.zero_min,Nat.add_zero]

/-- In two changes from the right one can return to the right or
reach the free left shuttle. These are the only two Green stops. -/
theorem right_two (n : ℕ) :
    D.extra (n+2) right = min D.bridge (2*D.rate + D.extra n right) := by
  rw [extra]
  have later (x : Q) : D.extra (n+1) (quiet x) =
      min (D.l x) (D.r x + D.extra n right) := by
    rw [extra,(D.free n).1,Nat.add_zero]
  apply le_antisymm
  · apply le_min
    · obtain ⟨x,hx,e⟩ := D.attained (fun x => D.r x + D.l x)
      exact (D.least_iff _ _).mpr ⟨x,hx,by
        rw [later,bridge,← e]
        omega⟩
    · obtain ⟨x,hx,e⟩ := D.attained D.r
      exact (D.least_iff _ _).mpr ⟨x,hx,by
        rw [later,rate,← e]
        omega⟩
  · obtain ⟨x,hx,e⟩ := D.attained (fun q => D.r q + D.extra (n+1) (quiet q))
    rw [← e, later]
    have hb : D.bridge ≤ D.r x + D.l x := D.below (fun q => D.r q + D.l q) hx
    have hr : D.rate ≤ D.r x := D.below D.r hx
    omega

theorem from_right (n : ℕ) : D.extra n right = min (n*D.rate) D.bridge := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [extra]
    | 1 =>
      obtain ⟨x,hx,e⟩ := D.attained (fun x => D.r x + D.l x)
      have le : D.rate ≤ D.bridge :=
        (D.below D.r hx).trans ((Nat.le_add_right _ _).trans e.le)
      simp [extra,rate,show D.least D.r ≤ D.bridge from le]
    | n+2 =>
      rw [D.right_two,ih n (by omega),Nat.add_mul]
      omega

theorem quiet_price (n : ℕ) (q : Q) :
    D.fare (n+1) q = (n+2)*D.base + D.start q +
      min (D.l q) (D.r q + min (n*D.rate) D.bridge) := by
  simp only [fare,extra,(D.free n).1,Nat.add_zero,D.from_right]

#print axioms right_two
#print axioms from_right
#print axioms quiet_price
end Desk
end PrimeWorkshop.Green
