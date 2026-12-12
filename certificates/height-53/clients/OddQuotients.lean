import clients.ParityProjection

/-! A signed sum over integers d > H with odd quotient ⌊k/d⌋.
Every term that survives is an ordinary integer Möbius value. -/
namespace CleanPeaches.OddQuotients
open Finset MovingPair ScaleDifference ParityProjection PaidWindow

def oddBit (d k : ℕ) : ℚ := ((k/d % 2 : ℕ) : ℚ)
def mu (d : ℕ) : ℚ := (ArithmeticFunction.moebius d : ℚ)
def tail (H k : ℕ) : ℚ := ∑ d ∈ Ioc H k, mu d * oddBit d k
def anchor (H : ℕ) : ℚ := ((H+1:ℕ):ℚ) * FirstPower.moebiusSlope H

theorem odd_bit (d k : ℕ) :
    ((k/d:ℕ):ℚ) - 2*((k/2/d:ℕ):ℚ) = oddBit d k := by
  have eq : k/2/d = k/d/2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 2]
  rw [eq]
  have h : oddBit d k + 2*((k/d/2:ℕ):ℚ) = ((k/d:ℕ):ℚ) := by
    unfold oddBit
    exact_mod_cast Nat.mod_add_div (k/d) 2
  linarith only [h]

private theorem floor_error (H k K : ℕ) (hk : k ≤ K) :
    error (base H) k =
      (∑ d ∈ Ioc H K, mu d * ((k/d : ℕ):ℚ)) + anchor H * ((k/(H+1) : ℕ):ℚ) := by
  by_cases small : k ≤ H
  · have vanish : ∑ d ∈ Ioc H K, mu d * ((k/d : ℕ):ℚ) = 0 := by
      apply sum_eq_zero
      intro d hd
      simp [Nat.div_eq_of_lt (small.trans_lt (mem_Ioc.mp hd).1)]
    rw [vanish,Nat.div_eq_of_lt (show k < H+1 by omega)]
    by_cases zero : k = 0
    · simp [zero,error]
    · simp [error,zero, PrefixRigidity.base_fit H k (by omega) small]
  have positive : 0 < k := by omega
  let f (d : ℕ) := mu d * ((k/d:ℕ):ℚ)
  have atK := floor_reading K k
  rw [PrefixRigidity.base_fit K k positive hk,
      Nat.div_eq_of_lt (show k < K+1 by omega),Nat.cast_zero,mul_zero,sub_zero,
      show Icc 1 K = Ioc 0 K by ext d; simp; omega] at atK
  have atH := floor_reading H k
  rw [show Icc 1 H = Ioc 0 H by ext d; simp; omega] at atH
  have split := sum_Ioc_consecutive f (Nat.zero_le H) (show H ≤ K by omega)
  rw [error,ite_eq_right positive.ne']
  unfold anchor
  dsimp only [f,mu] at split
  unfold mu
  linarith only [atK,atH,split]

/-- A two-scale difference turns all complete lap counts into bits.
The large rational coefficient occupies exactly one such column. -/
theorem parity_formula (H k : ℕ) :
    change (base H) k = tail H k + anchor H * bit H k := by
  unfold change parent tail
  rw [floor_error H k k le_rfl, floor_error H (k/2) k (Nat.div_le_self ..)]
  simp only [← odd_bit, mul_sub, sum_sub_distrib, mul_add, mul_sum]
  have h : ((k/(H+1):ℕ):ℚ) - 2*((k/2/(H+1):ℕ):ℚ) = bit H k := odd_bit (H+1) k
  rw [← h]
  simp only [← mul_assoc, mul_comm (2:ℚ) (mu _)]
  ring

/-- When k is large, evaluate the shorter side of the sum. -/
theorem complement {H k : ℕ} (positive : 0 < H) (after : H < k) :
    tail H k = -1 - ∑ d ∈ Ioc 0 H, mu d * oddBit d k := by
  have h := parity_formula 0 k
  have cap (j : ℕ) : (base 0).value j = 0 := by
    simp [floor_reading, FirstPower.moebiusSlope]
  have zero : anchor 0 = 0 := by simp [anchor,FirstPower.moebiusSlope]
  simp only [change,parent,error,ite_eq_right (show k ≠ 0 by omega),
    ite_eq_right (show k/2 ≠ 0 by omega),cap,zero,zero_mul,add_zero] at h
  have split := sum_Ioc_consecutive (fun d ↦ mu d * oddBit d k) (Nat.zero_le H) after.le
  unfold tail at *
  linarith only [h,split]

/-- The freely chosen center can be zero, integral, or rational. -/
def price (H N : ℕ) (a : ℚ) :=
  charge (fun k ↦ tail H k - a * bit H k) (2*N+1)

theorem centered (H N : ℕ) (a : ℚ) :
    charge (fun k ↦ change (base H) k - (anchor H + a) * bit H k) (2*N+1) =
      price H N a := by
  have h : (fun k ↦ change (base H) k - (anchor H + a) * bit H k) =
      (fun k ↦ tail H k - a * bit H k) := by
    funext k
    rw [parity_formula]
    ring
  rw [h]
  rfl

theorem tail_energy {H : ℕ} (pos : 0 < H) (N : ℕ) :
    (base H).energy ≤ (through (base H) N : ℝ) + (H:ℝ)^2/((N:ℝ)+1) := by
  have cap (i : ℕ) : -((H:ℝ)^2/(((i:ℝ)+1)*(i+2))) ≤
      -((base H).cellCharge i : ℝ) := by
    apply neg_le_neg
    have sq := pow_le_pow_left₀ (abs_nonneg _) (FirstPower.error_le pos (i+1)) 2
    rw [sq_abs] at sq
    unfold ResidueRow.cellCharge
    rw [base_value]
    have upper := div_le_div_of_nonneg_right sq (by positivity : (0:ℚ) ≤ ((i:ℚ)+1)*(i+2))
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_mul,Rat.cast_add,
      Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr upper
  have h := tail_lower (base H).hasSum_cellCharges.neg cap N
  have named : (through (base H) N : ℝ) = ∑ i ∈ range N, ((base H).cellCharge i : ℝ) := by
    simp [through]
  rw [named]
  simp only [sum_neg_distrib] at h
  linarith only [h]

/-- The full infinite weighted squared error is bounded by an integer
Möbius calculation up to 2N+1 at center zero, or by any rational recentering.
There is no asymptotic hypothesis in this inequality. -/
theorem energy_le {H N : ℕ} (pos : 0 < H) (hn : H ≤ N) (a : ℚ) :
    (base H).energy ≤ 12 * (price H N a : ℝ) + 10 * ((H:ℝ)^2/((N:ℝ)+1)) := by
  have projected := projection (PrefixRigidity.base_fit H) hn (anchor H + a)
  rw [centered] at projected
  have pair := (pair_bounds (base H) (2*N+1)).1
  rw [double,original,original] at pair
  have compare : through (base H) N ≤ 12 * price H N a +
      9 * (through (base H) (2*N+1) - through (base H) N) := by
    linarith only [pair,projected]
  have cast := (Rat.cast_le (K:=ℝ)).mpr compare
  push_cast at cast
  linarith only [cast,through_le_energy (base H) (2*N+1),tail_energy pos N]

/-- This window only grows as H to the power 3/2. -/
def short (H : ℕ) : ℕ := H * (H.sqrt + 1)

theorem short_le (H : ℕ) : (H:ℝ)^2 / ((short H:ℝ)+1) ≤ Real.sqrt ((H:ℝ)+1) := by
  have upper : (H:ℝ)+1 ≤ ((H.sqrt:ℝ)+1)^2 := by
    have h := Nat.sqrt_lt.mp (Nat.lt_succ_self H.sqrt)
    rw [pow_two]
    exact_mod_cast h
  have root := (Real.sqrt_le_left (by positivity)).mpr upper
  have eq := Real.sq_sqrt (by positivity : 0 ≤ (H:ℝ)+1)
  apply (div_le_iff₀ (by positivity)).mpr
  unfold short
  push_cast
  have rr : 0 ≤ Real.sqrt ((H:ℝ)+1) := Real.sqrt_nonneg _
  have step := mul_le_mul_of_nonneg_left root (mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) rr)
  linarith only [step,congrArg (fun z ↦ (H:ℝ)*z) eq,rr,Nat.cast_nonneg (α:=ℝ) H]

theorem square_route {C : ℝ}
    (often : ∀ K : ℕ, ∃ H ≥ K, ∃ a : ℚ,
      (price H (short H) a : ℝ) ≤ C * Real.sqrt ((H:ℝ)+1))
    {s : ℂ} (hs : 3/4 < s.re) (offPole : s ≠ 1) : riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_row_power (β:=1/2) _ (by linarith) (by linarith) offPole
  refine ⟨12*C+10,fun K ↦ ?_⟩
  obtain ⟨H,late,a,paid⟩ := often (max K 1)
  have pos : 0 < H := (le_max_right _ _).trans late
  have hn : H ≤ short H := Nat.le_mul_of_pos_right H (by omega)
  refine ⟨H,base H,(le_max_left _ _).trans late,PrefixRigidity.base_fit H,?_⟩
  rw [← Real.sqrt_eq_rpow]
  linarith only [energy_le pos hn a,paid,short_le H]

/-- A criterion for this *particular* family, with a fresh choice of center
and cutoff at each bound. The general core also permits other families. -/
def OddBudget : Prop :=
  ∀ m : ℕ, 0 < m → ∀ K : ℕ, ∃ H ≥ K, ∃ a : ℚ, (price H (H^2) a)^m ≤ (H:ℚ)+1

def BaseBudget : Prop :=
  ∀ m : ℕ, 0 < m → ∀ K : ℕ, ∃ H ≥ K, ((base H).bill H)^m ≤ (H:ℚ)+1

private theorem absorb_twice {x y : ℚ} {H m : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bound : x ≤ 12*y+10) (late : 9^(2*(2*m)) ≤ H) (paid : y^(2*(2*m)) ≤ (H:ℚ)+1) :
    x^m ≤ (H:ℚ)+1 := by
  have l : 9^(2*m) ≤ H :=
    (Nat.pow_le_pow_right (by decide : 0 < 9) (show 2*m ≤ 2*(2*m) by omega)).trans late
  have aux : (2*y+2)^(2*m) ≤ (H:ℚ)+1 :=
    absorb (by positivity) (by linarith only [hy]) late paid
  exact absorb hx (by linarith only [bound]) l aux

theorem odd_iff_base : OddBudget ↔ BaseBudget := by
  constructor
  · intro h m hm K
    obtain ⟨H,late,a,paid⟩ := h (2*(2*m)) (by omega) (max K (9^(2*(2*m))))
    have l := (le_max_right _ _).trans late
    have pos : 0 < H := lt_of_lt_of_le (by positivity) l
    have fee : (H:ℝ)^2/(((H^2:ℕ):ℝ)+1) ≤ 1 := by
      push_cast
      rw [div_le_one (by positivity)]
      linarith
    have cap : ((base H).bill H : ℝ) ≤ 12 * (price H (H^2) a : ℝ) + 10 := by
      linarith only [((base H).bill_encloses H).1,fee,
        energy_le pos (Nat.le_self_pow (n:=2) (by decide) H) a]
    exact ⟨H,(le_max_left _ _).trans late,
      absorb_twice (ResidueRow.bill_nonneg ..) (charge_nonneg ..)
        (by exact_mod_cast cap) l paid⟩
  · intro h m hm K
    obtain ⟨H,late,paid⟩ := h (2*(2*m)) (by omega) (max K (9^(2*(2*m))))
    have pair := (pair_bounds (base H) (2*H^2+1)).2
    rw [double,original,original] at pair
    have bound : charge (change (base H)) (2*H^2+1) ≤ 12 * (base H).bill H + 10 := by
      linarith only [pair,through_le (base H) (2*H^2+1) H, through_le (base H) (H^2) H,
        (base H).bill_nonneg H]
    refine ⟨H,(le_max_left _ _).trans late,-anchor H,?_⟩
    rw [← centered]
    simp only [add_neg_cancel,zero_mul,sub_zero]
    exact absorb_twice (charge_nonneg ..) (ResidueRow.bill_nonneg ..)
      bound ((le_max_right _ _).trans late) paid

theorem rh_of_odd (h : OddBudget) : _root_.RiemannHypothesis := by
  apply rh_of_finite_windows
  intro m hm K
  obtain ⟨H,late,paid⟩ := odd_iff_base.mp h m hm K
  exact ⟨H,base H,late,PrefixRigidity.base_fit H,paid⟩

end CleanPeaches.OddQuotients
