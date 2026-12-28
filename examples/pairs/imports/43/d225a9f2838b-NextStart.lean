import FlipDigits

/- A direct first witness. Solve the higher digits once. If they move
   forward, the low digit is free except for the mask requirement. -/
namespace NextStart
open Window.K Window.Samples FlipDigits
set_option maxHeartbeats 1000000

def above : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | b+1, x, r =>
    let y := above b (x/2) (r/2)
    2*y + if y = x/2 then max (x%2) (r%2) else r%2

theorem least (b x r : ℕ) (h : r<2^b) :
    x ≤ above b x r ∧ contains (above b x r) r ∧
      ∀ z ≥ x, contains z r → above b x r ≤ z := by
  induction b generalizing x r with
  | zero =>
    have hr : r=0 := by simp at h;omega
    subst r
    simp [above,contains,digit]
  | succ b ih =>
    rw [pow_succ] at h
    obtain ⟨e,c,l⟩ := ih (x/2) (r/2) (by omega)
    let y := above b (x/2) (r/2)
    let v := if y=x/2 then max (x%2) (r%2) else r%2
    have eq : above (b+1) x r=2*y+v := rfl
    have lb : r%2≤v ∧ v<2 := by unfold v;split <;> omega
    rw [eq]
    refine ⟨?_,?_,?_⟩
    · change x/2 ≤ y at e
      unfold v
      split <;> omega
    · apply (FlipDigits.split _ _).mpr
      rw [show (2*y+v)/2=y by omega,show (2*y+v)%2=v by omega]
      exact ⟨lb.1,c⟩
    · intro z big ok
      obtain ⟨a,q⟩ := (FlipDigits.split z r).mp ok
      have up : y≤z/2 := l (z/2) (by omega) q
      unfold v
      split <;> omega

def offset (m k n : ℕ) : ℕ :=
  let x := n+2^m-1
  above (m+1) x (k-2^(m+1)) - x

theorem earliest (m a k n t u : ℕ) (lo : 2^(m+1)≤k) (hi : k<2*2^(m+1))
    (active : 2≤t%4) :
    let j := offset m k n
    let d := stride (m+1) a*(2*u+1)
    j ≤ k-2^(m+1) ∧
      ¬(forecast k (n+j) d t ≡ ways (n+j+d*t) k [MOD 2^(2*a+3)]) ∧
      ∀ i < j, forecast k (n+i) d t ≡ ways (n+i+d*t) k [MOD 2^(2*a+3)] := by
  let x := n+2^m-1
  let r := k-2^(m+1)
  have pos := Nat.two_pow_pos m
  obtain ⟨ge,yes,bound⟩ := least (m+1) x r (by unfold r;omega)
  have addr (i : ℕ) : n+i+2^m-1=x+i := by unfold x;omega
  have ok : contains (x+offset m k n) r := by
    rw [show x+offset m k n=above (m+1) x r by unfold offset;change x+(above (m+1) x r-x)=_;omega]
    exact yes
  have min (i : ℕ) (h : contains (n+i+2^m-1) r) : offset m k n ≤ i := by
    rw [addr] at h
    have l := bound (x+i) (by omega) h
    change above (m+1) x r - x ≤ i
    omega
  dsimp only
  refine ⟨?_,(flips _ _ _ _ _ _ lo hi).mpr ⟨active,by rw [addr];exact ok⟩,?_⟩
  · obtain ⟨i,le,h⟩ := (ShiftError.exact_window m a k t u n _ lo hi).mpr
      ⟨active,le_rfl⟩ n le_rfl
    exact le_trans (min _ ((flips _ _ _ _ _ _ lo hi).mp h).2) le
  · intro i l
    apply Decidable.byContradiction
    intro bad
    exact l.not_ge (min _ ((flips _ _ _ _ _ _ lo hi).mp bad).2)
end NextStart
