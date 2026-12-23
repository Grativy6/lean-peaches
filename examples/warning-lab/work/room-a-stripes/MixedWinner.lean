import PoleCost

noncomputable section
namespace Stripes.Center

variable {A D a k j m q b : ℕ}

theorem natural_difference {x y : ℕ} (ne : x ≠ y) :
    ∃ t : ℕ, t ≤ Nat.log 2 (max x y) ∧ Exact ((x:ℚ)-y) (t:ℤ) := by
  have go {u v : ℕ} (lt : v < u) :
      ∃ t : ℕ, t ≤ Nat.log 2 u ∧ Exact ((u:ℚ)-v) (t:ℤ) := by
    have bound := Nat.ordProj_le 2 (by omega : u-v≠0)
    refine ⟨(u-v).factorization 2,Nat.le_log_of_pow_le (by decide)
      (bound.trans (Nat.sub_le _ _)),?_⟩
    rw [← Nat.cast_sub lt.le]
    exact ⟨by exact_mod_cast (by omega : u-v≠0),nat_cost _⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨t,small,hit⟩ := go lt
    rw [max_eq_right lt.le]
    refine ⟨t,small,sub_ne_zero.mpr (by exact_mod_cast ne),?_⟩
    rw [← neg_sub (a:=(y:ℚ)),padicValRat.neg,hit.eq]
  rw [max_eq_left gt.le]
  exact go gt

theorem three_log (j : ℕ) : 3*Nat.log 2 j ≤ j+2 := by
  by_cases zero : j=0
  · simp [zero]
  have go (n : ℕ) : 3*n ≤ 2^n+2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      by_cases small : n < 2
      · interval_cases n <;> decide
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ n)
      rw [pow_succ]
      omega
  exact (go _).trans (Nat.add_le_add_right (Nat.pow_log_le_self 2 zero) _)

structure Gap (a A q m D : ℕ) : Prop where
  pos : 1 ≤ m
  cut : A < 2^(m+1)
  cheap : A+3*m < 2*q
  early : m < q
  above : A < a
  tall : a < 2^(D+1)
  space : 8*D ≤ 2^q
  shift : Exact ((a:ℚ)-A) q

/-- Without any restriction on the number of other set bits,
    every non-distinguished term costs at least -3m. -/
theorem other_price (g : Gap a A q m D) (diff : j ≠ A) (out : j ≠ a) :
    ∃ t : ℕ, Exact ((a:ℚ)-j) t ∧
      -(3*(m:ℤ)) ≤ (j:ℤ)-Nat.log 2 j-1-2*t ∧ (t ≤ m ∨ 3*t ≤ j+2) := by
  have mpos := g.pos
  have cost := three_log j
  by_cases low : j < 2^q
  · obtain ⟨t,bound,price⟩ := natural_difference diff.symm
    have short : max A j < 2^q := max_lt
      (g.cut.trans_le (Nat.pow_le_pow_right (by decide) g.early)) low
    have nonzero : max A j ≠ 0 := by omega
    have less := bound.trans_lt (Nat.log_lt_of_lt_pow nonzero short)
    have move := price.add (g.shift.high.of_le (by omega))
    rw [add_comm,sub_add_sub_cancel] at move
    refine ⟨t,move,?_⟩
    by_cases left : j ≤ A
    · have upper : Nat.log 2 A ≤ m := by
        have nz : A ≠ 0 := by omega
        exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow nz g.cut)
      have := Nat.log_mono_right (b:=2) left
      rw [max_eq_left left] at bound
      have := Nat.log_le_self 2 j
      omega
    · rw [max_eq_right (by omega : A ≤ j)] at bound
      omega
  · obtain ⟨t,bound,price⟩ := natural_difference out.symm
    refine ⟨t,price,?_⟩
    by_cases left : j ≤ a
    · have nz : a ≠ 0 := by have := g.above;omega
      have upper := Nat.log_lt_of_lt_pow nz g.tall
      have := Nat.log_mono_right (b:=2) left
      have := g.space
      rw [max_eq_left left] at bound
      omega
    · rw [max_eq_right (by omega : a ≤ j)] at bound
      omega

theorem nonleading (g : Gap a A q m D) (lo : j ≤ k) (diff : j ≠ A) (out : j ≠ a) :
    High ((w k j:ℚ)/(((a:ℚ)-j)^2*Offset k j)) (-(3*(m:ℤ))) := by
  obtain ⟨t,price,bound,_⟩ := other_price g diff out
  have lower := pole_lower lo
  have inv : Exact (((a:ℚ)-j)^2)⁻¹ (-(2*(t:ℤ))) :=
    ⟨inv_ne_zero price.sq.ne,by rw [padicValRat.inv,price.sq.eq]⟩
  rw [div_mul_eq_div_div_swap,div_eq_mul_inv _ (((a:ℚ)-j)^2)]
  exact (lower.mul inv.high).of_le (by omega)

theorem mixed_order (g : Gap a (2*b+1) q m D) (inside : a ≤ k)
    (near : 2^m ∣ k-b) :
    Exact (mixed a k (2*k+1)) ((2*(b:ℤ)+1)-1-τ b-2*q) := by
  have early := g.above.trans_le inside
  have short : b < 2^m := by have := g.cut;rw [pow_succ] at this;omega
  apply unique_term early.le g.above
  · have term := (near_exact near short early.le).div g.shift.sq
    rw [div_mul_eq_div_div_swap]
    exact term
  intro j le out diff
  have := g.cheap
  exact (nonleading g le diff out).of_le (by omega)

end Stripes.Center
