import SevenCriterion

/- Two surviving tests constrain the very same odd square target.
   The price of distinguishing their translated offsets is linear
   in the larger width. -/
noncomputable section
namespace Stripes.Seven
open Center Slide SquareTest

variable {m n e f u v : ℕ}

def target : ℚ := -449/(15*201601^2)

theorem square_target (test : 2^(m+e) ∣ check (unitWidth m) u) :
    High (target*(shifted (unitWidth m) u:ℚ)^2-(↑(1:ℕ):ℚ)) (↑(m+e:ℕ)) := by
  rw [← unit_mul (by decide : Odd (15*201601^2:ℕ))]
  convert (power_div test).neg using 1
  unfold target check
  push_cast
  ring

theorem size (late : 28 ≤ m) (short : 15*u < unitWidth m) :
    0 < shifted (unitWidth m) u ∧ shifted (unitWidth m) u < 2^(m+17) := by
  have expand : 2^(m+17) = unitWidth m*2^19 := by
    rw [unitWidth,← pow_add,show m-2+19=m+17 by omega]
  unfold shifted
  omega

theorem separate (late : 28 ≤ m) (later : m < n) (short : 15*u < unitWidth m) (v : ℕ) :
    shifted (unitWidth m) u < shifted (unitWidth n) v := by
  have growth : 2*unitWidth m ≤ unitWidth n := by
    rw [unitWidth,unitWidth,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold shifted
  omega

theorem overlap_limit (late : 28 ≤ m) (later : m < n)
    (small : 15*u < unitWidth m) (next : 15*v < unitWidth n)
    (one : 2^(m+e) ∣ check (unitWidth m) u)
    (two : 2^(n+f) ∣ check (unitWidth n) v) :
    min (m+e) (n+f) ≤ n+18 := by
  obtain ⟨positive,short⟩ := size late small
  have last := (size (late.trans later.le) next).2
  have bound := short.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m+17 ≤ n+17))
  have cap : shifted (unitWidth m) u+shifted (unitWidth n) v < 2^(n+18) := by
    rw [show n+18=n+17+1 from rfl,pow_succ]
    omega
  have left := (square_target one).of_le (show (↑(min (m+e) (n+f)):ℤ) ≤ ↑(m+e:ℕ) by omega)
  have right := (square_target two).of_le (show (↑(min (m+e) (n+f)):ℤ) ≤ ↑(n+f:ℕ) by omega)
  by_contra! bad
  have price : OrderTwo 0 (↑(1:ℕ):ℤ) := OrderTwo.unit (by decide)
  exact (separate late later small v).ne (same_target left right positive price cap (by omega))

/-- A stable survivor must pay for all the requested checks at the
    same offset. This predicate only asks for the last one used here. -/
def Long (m : ℕ) :=
  28 ≤ m ∧ ∃ u : ℕ, Odd u ∧ 15*u < unitWidth m ∧
    High (reading m u (m-4)) (↑(2*m+(m-4):ℕ))

theorem near_double (one : Long m) (two : Long n) (later : m < n) : 2*m ≤ n+22 := by
  obtain ⟨a,u,odd,small,test⟩ := one
  obtain ⟨b,v,odd',next,test'⟩ := two
  have low := (criterion a odd (by omega : m-4+4 ≤ m)).mp test
  have high := (criterion b odd' (by omega : n-4+4 ≤ n)).mp test'
  have := overlap_limit a later small next low high
  omega

theorem chain {d : ℕ → ℕ} (good : ∀ j ≤ n, Long (d j))
    (grows : ∀ j < n, d j < d (j+1)) : 22+6*2^n ≤ d n := by
  induction n with
  | zero => have := (good 0 le_rfl).1;omega
  | succ j ih =>
    have prev := ih (fun i hi => good i (by omega)) (fun i hi => grows i (by omega))
    have := near_double (good j (by omega)) (good (j+1) le_rfl) (grows j (by omega))
    rw [pow_succ]
    omega

end Stripes.Seven
