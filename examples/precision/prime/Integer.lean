import Square

/-! Clear the denominators of a difference at two integer cutoffs.
This is an identity over the reals, not a floating-point decoder. -/
namespace Twist27
open New Real Finset Quiet24
noncomputable section
variable {q : ℕ} [NeZero q]

def digit (P : Parameters) (q n : ℕ) : ℕ := by
  classical
  exact if (n:ZMod q) = 1 ∧ IsPrimePow n then (1 - chiK P.d n).toNat else 0

theorem at_digit (P : Parameters) (q n : ℕ) :
    lambdaKResidueClass P.d q n = digit P q n * log n.minFac := by
  classical
  have nonneg : 0 ≤ 1 - chiK P.d n := by
    exact_mod_cast (one_sub_chiK_mem_Icc P.d n).1
  have real : ((1 - chiK P.d n).toNat : ℝ) = 1 - (chiK P.d n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg nonneg
  rw [lambdaKResidueClass,digit]
  by_cases h : (n:ZMod q) = 1 <;> by_cases e : IsPrimePow n <;>
    simp [ArithmeticFunction.vonMangoldt.residueClass,h,e,ArithmeticFunction.vonMangoldt_apply,real]
  ring

def weight (N n : ℕ) := (N-n)*(N.factorial/n)
def product (P : Parameters) (q X N : ℕ) : ℕ :=
  ∏ n ∈ Icc 1 N, n.minFac ^ (digit P q n * weight N (max n X))

theorem positive (P : Parameters) (q X N : ℕ) : 0 < product P q X N :=
  prod_pos fun n _ ↦ pow_pos (Nat.minFac_pos n) _

theorem weight_eq {N n : ℕ} (h : n ∈ Icc 1 N) :
    (weight N n:ℝ) = (N:ℝ) * N.factorial * (1/(n:ℝ) - 1/N)⁺ := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr lo
  have pN : (0:ℝ) < N := Nat.cast_pos.mpr (lo.trans hi)
  have diff := sub_nonneg.mpr (one_div_le_one_div_of_le pn (Nat.cast_le.mpr hi))
  rw [weight,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_div (Nat.dvd_factorial lo hi) pn.ne',
    posPart_eq_self.mpr diff]
  field_simp

theorem piece {n X N : ℕ} (early : 0 < X) (ord : X < N) (h : n ∈ Icc 1 N) :
    (1/(n:ℝ) - 1/N)⁺ - (1/(n:ℝ) - 1/X)⁺ = (1/((max n X:ℕ):ℝ) - 1/N)⁺ := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr lo
  have px : (0:ℝ) < X := Nat.cast_pos.mpr early
  rcases le_total n X with s|s
  · rw [max_eq_right s,posPart_eq_self.mpr
        (sub_nonneg.mpr (one_div_le_one_div_of_le pn (Nat.cast_le.mpr hi))),
      posPart_eq_self.mpr (sub_nonneg.mpr (one_div_le_one_div_of_le pn (Nat.cast_le.mpr s))),
      posPart_eq_self.mpr (sub_nonneg.mpr (one_div_le_one_div_of_le px (Nat.cast_le.mpr ord.le)))]
    ring
  · rw [max_eq_left s,posPart_eq_zero.mpr
          (sub_nonpos.mpr (one_div_le_one_div_of_le px (Nat.cast_le.mpr s))),sub_zero]

variable {X N : ℕ}

theorem encode (P : Parameters) (lo : 0 < X) (ord : X < N) :
    log (product P q X N) = (N:ℝ) * N.factorial * (ramp P q N - ramp P q X) := by
  rw [expansion P (Nat.cast_pos.mpr (lo.trans ord)) le_rfl,
    expansion P (Nat.cast_pos.mpr lo) (Nat.cast_le.mpr ord.le),
    product,Nat.cast_prod,Real.log_prod,← sum_sub_distrib,mul_sum]
  · refine sum_congr rfl fun n hn ↦ ?_
    have h : max n X ∈ Icc 1 N := mem_Icc.mpr
      ⟨(mem_Icc.mp hn).1.trans (le_max_left ..),max_le (mem_Icc.mp hn).2 ord.le⟩
    rw [Nat.cast_pow,log_pow,Nat.cast_mul,weight_eq h,← mul_sub,piece lo ord hn,at_digit]
    ring
  · exact fun n _ ↦ (Nat.cast_pos.mpr (pow_pos (Nat.minFac_pos n) _)).ne'

theorem same_product (P R : Parameters) (lo : 0 < X) (ord : X < N)
    (e : ramp P q N - ramp P q X = ramp R q N - ramp R q X) :
    product P q X N = product R q X N := by
  have u : (0:ℝ) < product P q X N := Nat.cast_pos.mpr (positive ..)
  have v : (0:ℝ) < product R q X N := Nat.cast_pos.mpr (positive ..)
  have eq : log (product P q X N) = log (product R q X N) := by
    rw [encode P lo ord,encode R lo ord,e]
  exact Nat.cast_injective (R:=ℝ) (Real.log_injOn_pos u v eq)

theorem own (P : Parameters) (hq : P.q₀ = q) (ord : X < N) (after : P.d^2 < N) :
    P.d ∣ product P q X N := by
  have h : (P.d^2:ℕ) ∈ Icc 1 N := mem_Icc.mpr ⟨pow_pos P.d_prime.pos _,after.le⟩
  have hit : 0 < digit P q (P.d^2) := by
    have pos : 0 < log (P.d:ℝ) := log_pos (Nat.one_lt_cast.mpr P.d_prime.one_lt)
    rw [← at_square P hq,at_digit] at pos
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,Nat.cast_zero,zero_mul] at pos
    exact pos.false
  have pow : 0 < weight N (max (P.d^2) X) := by
    have lo : 0 < max (P.d^2) X := lt_max_of_lt_left (mem_Icc.mp h).1
    have hi := max_lt after ord
    have dv := Nat.dvd_factorial lo hi.le
    exact Nat.mul_pos (Nat.sub_pos_of_lt hi)
      (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) dv) lo)
  unfold product
  apply (P.d_prime.prime.dvd_finsetProd_iff _).mpr
  refine ⟨P.d^2,h,?_⟩
  rw [P.d_prime.pow_minFac (by decide : 2 ≠ 0)]
  exact dvd_pow_self _ (Nat.mul_pos hit pow).ne'

theorem identifies (P : Parameters) (hq : P.q₀ = q) (R : Parameters)
    (div : P.d ∣ product R q X N) : R.d = P.d := by
  by_contra ne
  obtain ⟨n,_,dv⟩ := (P.d_prime.prime.dvd_finsetProd_iff _).mp div
  have base : P.d ∣ n.minFac := P.d_prime.dvd_of_dvd_pow dv
  have pos : 0 < digit R q n := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,zero_mul,pow_zero] at dv
    exact P.d_prime.not_dvd_one dv
  have nbig : 1 < n.minFac := P.d_prime.one_lt.trans_le (Nat.le_of_dvd (Nat.minFac_pos _) base)
  have zero := isolated P hq R ne (base.trans (Nat.minFac_dvd _))
  rw [at_digit] at zero
  exact (mul_pos (Nat.cast_pos.mpr pos) (log_pos (Nat.one_lt_cast.mpr nbig))).ne' zero

/-- Taking a difference cancels the unknown derivative constant. -/
def gap (P : Parameters) (q : ℕ) [NeZero q] (X N : ℕ) : ℝ :=
  primeRemainder P.d q X - primeRemainder P.d q N

theorem gap_eq (P : Parameters) :
    gap P q X N = (log N - log X) / q.totient - (ramp P q N - ramp P q X) := by
  unfold gap primeRemainder ramp
  ring

theorem two_samples (P : Parameters) (hq : P.q₀ = q) (R : Parameters)
    (lo : 0 < X) (ord : X < N) (after : P.d^2 < N)
    (eq : gap P q X N = gap R q X N) : R.d = P.d := by
  rw [gap_eq,gap_eq,sub_right_inj] at eq
  have dv := own P hq ord after
  rw [same_product P R lo ord eq] at dv
  exact identifies P hq R dv

theorem at_one (P : Parameters) :
    ramp P q 1 = 0 := by
  rw [expansion (n:=1) P zero_lt_one (by norm_num)]
  simp

theorem one_sample (P : Parameters) (hq : P.q₀ = q) (R : Parameters)
    (after : P.d^2 < N) (eq : ramp P q N = ramp R q N) : R.d = P.d := by
  have ord : 1 < N := (Nat.one_le_pow 2 _ P.d_prime.pos).trans_lt after
  apply two_samples P hq R (by decide : 0 < 1) ord after
  rw [gap_eq,gap_eq,eq,Nat.cast_one,at_one,at_one]

end
end Twist27
