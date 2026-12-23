import BorrowIdentity

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open Window.K
variable {E : ℕ}

/-- On a delayed path the n-bit truncation already settles the
    clock. The valuation is exact because precisely the next digit
    of x differs from the truncated number. -/
theorem clock (p : Prefix A a n) (c : Choice A b β x C D W)
    (s : Stops A x E) (delay : n < E) :
    Exact (moment A (x%2^n) 1) ((E:ℤ)-3) := by
  have room := s.before_end c
  have lower := p.old
  have short := s.first n (by omega) delay
  have high := s.hit
  have fit := p.limits.2.2.2.1
  have cut := under s (by omega) fit delay
  have same : x%2=(x%2^n)%2 := by
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 2^n from dvd_pow_self _ (by omega))]
  have matchLow : x%2^(E-1)=x%2^n%2^(E-1) := by
    rw [Nat.mod_eq_of_lt (show x%2^n < 2^(E-1) from (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : n ≤ E-1))),cut]
  have previous := (c.data.dom.precision same (by omega : 1 ≤ E-1)).mpr matchLow
  have precise := previous.add (c.high.of_le (by omega))
  rw [sub_add_cancel,show ((E-1:ℕ):ℤ)+1-(3:ℕ)=E-(3:ℤ) by omega] at precise
  apply visible precise
  intro enough
  have agree := (c.data.dom.precision same (by omega : 1 ≤ E)).mp
    ((enough.sub (c.high.of_le (by omega))).of_le (by omega))
  rw [Nat.mod_eq_of_lt (show x%2^n < 2^E from (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    (Nat.pow_le_pow_right (by decide) delay.le))] at agree
  omega

theorem once (p : Prefix A a n) : Exact (A:ℚ) 1 := by
  have rem := ends_two p
  have order : OrderTwo 1 (A:ℤ) :=
    ⟨by norm_num;omega,by norm_num;omega⟩
  simpa using of_order order

theorem ordinary_order (p : Prefix A a n) (below : u < A)
    {v : ℤ} (hit : Exact (moment A u 1) v) :
    ((ways A u).factorization 2:ℤ)=v+1+((A-1).choose u).factorization 2 := by
  have le : u ≤ A-1 := by omega
  have right : Exact (((A-1).choose u):ℚ) (((A-1).choose u).factorization 2) :=
    ⟨by exact_mod_cast (Nat.choose_pos le).ne',nat_cost _⟩
  have result := hit.mul ((once p).mul right)
  rw [Center.ordinary below] at result
  have value := result.eq
  have pos : (ways A u:ℚ)≠0 := by exact_mod_cast (Window.K.positive A u).ne'
  rw [padicValRat.mul (by simp) pos,padicValRat.pow,padicValRat.neg,padicValRat.one,nat_cost] at value
  omega

theorem balance (p : Prefix A a n) (c : Choice A b β x C D W)
    (s : Stops A x E) (delay : n < E) :
    (ways A (x%2^n)).factorization 2 + (C-A)+4=2*E := by
  have old := p.old
  have carry := complementary p s delay
  have result := ordinary_order p (s.first _ (by omega) delay) (clock p c s delay)
  have cost := c.cost
  unfold Run.cost at cost
  omega

end Stripes.BorrowTime
