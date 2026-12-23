import TwentyNine
namespace Window.PrimeBand
open Window.K Window.Warning Window.Growing

-- Row s records how far the allowance is below p-1.
-- Column j measures distance from the right end of the period.
def stair : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s+1, 0 => (s+1)%2
  | s+1, j+1 => stair s j + stair s (j+1)

def turn (s j : ℕ) : ℤ := 1+(-1:ℤ)^(s-j)*2^j*stair s j

variable {s j : ℕ}

theorem stair_end (s : ℕ) : stair s s=0 := by
  have all (s i : ℕ) (le : s ≤ i) : stair s i=0 := by
    induction s generalizing i with
    | zero => rfl
    | succ s ih =>
      cases i with
      | zero => omega
      | succ i => rw [stair,ih i (by omega),ih _ (by omega),zero_add]
  exact all s _ le_rfl

theorem stair_pos (pos : 0<j) (inside : j < s) : 0<stair s j := by
  induction s generalizing j with
  | zero => omega
  | succ s ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [stair]
      by_cases old : j+1<s
      · have := ih pos old;omega
      · by_cases first : j=0
        · have : s=1 := by omega
          subst j s
          decide
        exact Nat.add_pos_left (ih (by omega) (by omega)) _

theorem stair_bound (s j : ℕ) : stair s j≤2^(s-1) := by
  induction s generalizing j with
  | zero => simp [stair]
  | succ s ih =>
    cases j with
    | zero => rw [stair];have := Nat.two_pow_pos (s+1-1);omega
    | succ j =>
      cases s with
      | zero => simp [stair]
      | succ s =>
        have a := ih j
        have b := ih (j+1)
        rw [Nat.add_sub_cancel] at a b
        rw [stair,Nat.add_sub_cancel,pow_succ]
        omega

theorem stair_tight (s j : ℕ) (large : 2≤s) : stair s j ≤ 2^(s-2) := by
  induction s,large using Nat.le_induction generalizing j with
  | base =>
    cases j with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ j => simp [stair]
  | succ s low ih =>
    cases j with
    | zero => rw [stair];have := Nat.two_pow_pos (s+1-2);omega
    | succ j =>
      rw [stair,show s+1-2=s-2+1 by omega,pow_succ]
      have := ih j
      have := ih (j+1)
      omega

theorem right (s : ℕ) : turn s 0=((s+1)%2:ℕ) := by
  by_cases e : s%2=0
  · have p : stair s 0=0 := by cases s <;> simp_all [stair]
    simp [turn,p,show (s+1)%2=1 by omega]
  · have p : stair s 0=1 := by cases s with
                              | zero => simp at e
                              | succ s => rw [stair];omega
    have eq := Nat.mod_add_div s 2
    have odd : (-1:ℤ)^s= -1 := by
      conv => lhs;rhs;rw [show s=2*(s/2)+1 by omega]
      rw [pow_succ,pow_mul]
      norm_num
    simp [turn,p,odd,show (s+1)%2=0 by omega]

theorem diagonal (s : ℕ) : turn s s=1 := by simp [turn,stair_end]

theorem recurse (small : j < s) :
    turn (s+1) (j+1)=2*turn s j-turn s (j+1) := by
  unfold turn
  rw [stair,show s+1-(j+1)=s-j by omega,show s-j=s-(j+1)+1 by omega,pow_succ (-1:ℤ),pow_succ (2:ℤ)]
  push_cast
  ring

end Window.PrimeBand
