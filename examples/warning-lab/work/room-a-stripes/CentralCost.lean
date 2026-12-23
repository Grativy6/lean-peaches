import CenterSquare

noncomputable section
namespace Stripes.Center
open Finset

/-- Zero satisfies every lower bound. Its library valuation is not infinity. -/
def High (x : ℚ) (n : ℤ) := x=0 ∨ n ≤ padicValRat 2 x

structure Exact (x : ℚ) (n : ℤ) : Prop where
  ne : x ≠ 0
  eq : padicValRat 2 x=n

variable {x y : ℚ} {a b : ℤ} {i k : ℕ}

theorem Exact.high (h : Exact x a) : High x a := Or.inr h.eq.ge

theorem Exact.le (h : Exact x a) (hy : High x b) : b ≤ a :=
  (hy.resolve_left h.ne).trans h.eq.le

theorem High.of_le (h : High x a) (le : b ≤ a) : High x b :=
  h.imp_right (fun t => le.trans t)

theorem High.add (h : High x a) (g : High y a) : High (x+y) a := by
  rcases h with rfl|l
  · simpa using g
  rcases g with rfl|r
  · exact Or.inr (by simpa using l)
  by_cases zero : x+y=0
  · exact Or.inl zero
  exact Or.inr ((le_min l r).trans (padicValRat.min_le_padicValRat_add zero))

theorem High.neg (h : High x a) : High (-x) a := by
  simpa [High,padicValRat.neg] using h

theorem High.sub (h : High x a) (g : High y a) : High (x-y) a := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem High.mul (h : High x a) (g : High y b) : High (x*y) (a+b) := by
  by_cases hx : x=0
  · simp [High,hx]
  by_cases hy : y=0
  · simp [High,hy]
  exact Or.inr (by rw [padicValRat.mul hx hy]; exact add_le_add (h.resolve_left hx) (g.resolve_left hy))

theorem High.sum {s : Finset ℕ} {f : ℕ → ℚ}
    (h : ∀ j ∈ s, High (f j) a) : High (∑ j ∈ s, f j) a := by
  induction s using Finset.induction_on with
  | empty => simp [High]
  | @insert j s absent ih =>
    rw [sum_insert absent]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Exact.add (h : Exact x a) (g : High y (a+1)) : Exact (x+y) a := by
  by_cases zy : y=0
  · simpa [zy] using h
  have ny := g.resolve_left zy
  have n : x+y ≠ 0 := by
    intro eq
    have := h.le (by rw [eq_neg_of_add_eq_zero_left eq]; exact g.neg : High x (a+1))
    omega
  exact ⟨n,(padicValRat.add_eq_of_lt n h.ne zy (by have := h.eq;omega)).trans h.eq⟩

theorem Exact.mul (h : Exact x a) (g : Exact y b) : Exact (x*y) (a+b) :=
  ⟨mul_ne_zero h.ne g.ne,by rw [padicValRat.mul h.ne g.ne,h.eq,g.eq]⟩

theorem Exact.div (h : Exact x a) (g : Exact y b) : Exact (x/y) (a-b) :=
  ⟨div_ne_zero h.ne g.ne,by rw [padicValRat.div h.ne g.ne,h.eq,g.eq]⟩

theorem Exact.sq (h : Exact x a) : Exact (x^2) (2*a) := by
  simpa only [pow_two,two_mul] using h.mul h

theorem nat_cost (n : ℕ) :
    padicValRat 2 (n:ℚ) = n.factorization 2 := by
  rw [padicValRat.of_nat,Nat.multiplicity_eq_factorization Nat.prime_two]

theorem weight (lo : i ≤ k) :
    Exact (w k i:ℚ) ((i:ℤ)+(k.choose i).factorization 2) := by
  have pos := Nat.choose_pos lo
  have two : padicValRat 2 (2:ℚ)=1 := by simpa using padicValRat.self (by decide : 1<2)
  rw [w]
  push_cast
  constructor
  · positivity
  rw [padicValRat.mul (by simp : (-2:ℚ)^i ≠ 0) (by positivity),
      padicValRat.pow,padicValRat.neg,two,nat_cost,mul_one]

theorem at_center_order (k : ℕ) :
    Exact (moment (2*k+1) k 1) (2*(k:ℤ)-((2*k).choose k).factorization 2) := by
  have h := at_center k
  have den : (2*k+1) * ((2*k).choose k:ℚ) ≠ 0 := by
    have := Nat.choose_pos (by omega : k ≤ 2*k)
    positivity
  have nz : moment (2*k+1) k 1 ≠ 0 := by
    intro z
    rw [z,zero_mul] at h
    exact (by simp : (4:ℚ)^k*(-1)^k ≠ 0) h.symm
  have f : padicValRat 2 (4:ℚ)=2 := by
    rw [show (4:ℚ)=(2:ℚ)^2 by norm_num,padicValRat.pow]
    have t : padicValRat 2 (2:ℚ)=1 := by simpa using padicValRat.self (by decide : 1<2)
    simp [t]
  have odd := Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*k+1)
  have eq := congrArg (padicValRat 2) h
  rw [padicValRat.mul nz (by exact_mod_cast den),
      padicValRat.mul (by positivity : ((2*k+1:ℕ):ℚ) ≠ 0) (by
        have := Nat.choose_pos (by omega : k ≤ 2*k)
        positivity),nat_cost,nat_cost,odd,
      padicValRat.mul (by positivity) (by simp),padicValRat.pow,padicValRat.pow,
      padicValRat.neg,padicValRat.one,f] at eq
  exact ⟨nz,by omega⟩

theorem central_dominates (lo : i ≤ k) (big : 16 ≤ k) :
    High (moment (2*k+1) k 1) ((i:ℤ)+(k.choose i).factorization 2+1) := by
  have grow (n : ℕ) (large : 5 ≤ n) : 4*n < 2^n := by
    induction n,large using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];omega
  have price := Nat.pow_log_le_self 2 (by omega : 2*k ≠ 0)
  have bound := grow _ (Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^5 ≤ 2*k))
  have first := Nat.factorization_choose_le_log (p:=2) (n:=2*k) (k:=k)
  have other := Nat.factorization_choose_le_log (p:=2) (n:=k) (k:=i)
  have := Nat.log_mono_right (b:=2) (by omega : k ≤ 2*k)
  exact (at_center_order k).high.of_le (by omega)

end Stripes.Center
