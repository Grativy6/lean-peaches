import FourMissing

noncomputable section
namespace Stripes
open Polynomial

theorem base_zero (n i : ℕ) (hi : i ≤ n) : (base n).eval (i:ℤ) = 0 := by
  induction n with
  | zero => simp [base, Nat.eq_zero_of_le_zero hi]
  | succ n ih =>
    rcases hi.eq_or_lt with eq|lt
    · simp [eq,base]
    · simp [base,ih (Nat.le_of_lt_succ lt)]

theorem base_later (n i : ℕ) (hi : n < i) :
    (base n).eval (i:ℤ) * ((i-(n+1)).factorial : ℤ) = (i.factorial : ℤ) := by
  induction n with
  | zero =>
    cases i with
    | zero => omega
    | succ i => simp [base,Nat.factorial_succ]
  | succ n ih =>
    have e : i-(n+1)=i-(n+2)+1 := by omega
    specialize ih (by omega)
    rw [e,Nat.factorial_succ,← e,Nat.cast_mul,Nat.cast_sub (show n+1 ≤ i by omega)] at ih
    rw [base,eval_mul,eval_sub,eval_X,eval_C]
    push_cast at ih ⊢
    rw [← ih]
    ring

theorem base_sample (n : ℕ) :
    (base n).eval ((n+1:ℕ):ℤ) = ((n+1).factorial : ℤ) := by
  simpa using base_later n (n+1) (Nat.lt_succ_self n)

theorem segment_at (k n i : ℕ) (hi : i ≤ n) :
    (segment k n).eval (i:ℤ) =
      w k i * (i.factorial:ℤ) * (-1)^(n-i)*((n-i).factorial:ℤ) := by
  induction n with
  | zero => simp [Nat.eq_zero_of_le_zero hi,segment,w]
  | succ n ih =>
    rcases hi.eq_or_lt with eq|lt
    · subst i
      rw [segment,eval_add,eval_mul,eval_mul,base_sample]
      simp
    · have h := Nat.le_of_lt_succ lt
      rw [segment,eval_add,eval_mul,eval_mul,eval_sub,eval_X,eval_C,ih h,base_zero n i h,
        Nat.succ_sub h, pow_succ, Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_sub h]
      ring

theorem sample (k i : ℕ) (hi : i ≤ k) :
    (segment k k).eval (i:ℤ) = (-1:ℤ)^k * ((k.factorial:ℤ) * 2^i) := by
  have fact := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_factorial_mul_factorial hi)
  push_cast at fact
  rw [segment_at k k i hi,w,show (-2:ℤ)=(-1)*2 by decide, mul_pow,← fact]
  have sign : (-1:ℤ)^i * (-1)^(k-i) = (-1:ℤ)^k := by rw [← pow_add,Nat.add_sub_of_le hi]
  rw [← sign]
  ring

/-- Any polynomial of the prescribed degree taking the full-count values
    on 0 through k gives the interpolant, up to its leading sign. -/
theorem interpolate (k : ℕ) (P : ℤ[X]) (deg : P.natDegree ≤ k)
    (ev : ∀ i : ℕ, i ≤ k → P.eval (i:ℤ) = (k.factorial:ℤ) * 2^i) :
    segment k k = C ((-1:ℤ)^k) * P := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin (k+1) => (i.val:ℤ))
    (fun _ _ h => Fin.ext (Nat.cast_injective h))
  · intro i
    rw [sample k i (Nat.le_of_lt_succ i.isLt),eval_mul,eval_C,ev i (Nat.le_of_lt_succ i.isLt)]
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le (segment_degree k k) ((natDegree_C_mul_le _ P).trans deg))

theorem same_points (k : ℕ) (P : ℤ[X]) (deg : P.natDegree ≤ k)
    (ev : ∀ i : ℕ, i ≤ k → P.eval (i:ℤ) = (k.factorial:ℤ) * 2^i) :
    points (segment k k) = points P := by
  rw [points,interpolate k P deg ev,Polynomial.map_mul,Polynomial.map_C,roots_C_mul]
  · rfl
  · simp [up]

end Stripes
