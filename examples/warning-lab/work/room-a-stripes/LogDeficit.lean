import LevelSum

namespace Stripes.Density
open Window.Roots

/-- For large d, a prefix of twice the binary logarithm of d
    suffices. The correction is quadratic only in that logarithm. -/
def bill (d : ℕ) := 2*d + 8*(Nat.clog 2 d)^2
def short (d : ℕ) := max 4 ((tri d).log2+1)

theorem short_fits (d : ℕ) : 4 ≤ short d ∧ tri d < 2^short d :=
  ⟨le_max_left _ _,Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))⟩

theorem square_cost {m : ℕ} (large : 7 ≤ m) : m^2 ≤ 2^(m-1) := by
  induction m,large using Nat.le_induction with
  | base => decide
  | succ n start ih =>
    rw [Nat.succ_sub_one]
    have step : 2^n = 2^(n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    rw [step]
    nlinarith

theorem big (d : ℕ) (large : 64 < d) :
    let m := Nat.clog 2 d
    4 ≤ 2*m ∧ tri d < 2^(2*m) ∧ 2*m ≤ d ∧ m^2 ≤ d := by
  let m := Nat.clog 2 d
  have cap : d ≤ 2^m := Nat.le_pow_clog (by decide) _
  have enough : 7 ≤ m := by
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ 6)
    omega
  have square : m^2 ≤ d := (square_cost enough).trans
    (Nat.pow_pred_clog_lt_self 2 (by omega : 1 < d)).le
  have less : tri d < d^2 := by
    unfold tri
    have p : d*(d+1) < 2*d^2 := by nlinarith
    omega
  change 4 ≤ 2*m ∧ tri d < 2^(2*m) ∧ 2*m ≤ d ∧ m^2 ≤ d
  refine ⟨by omega,less.trans_le ?_,by nlinarith,square⟩
  rw [mul_comm 2 m,pow_mul]
  exact Nat.pow_le_pow_left cap _

/-- Only arithmetic about the bit length is enumerated, not k. -/
theorem small_lengths : ∀ i : Fin 65,
    let d := i.val
    min (2*tri d) (2*(d-short d)+4*tri (short d)) ≤ min (bill d) (11*d) := by
  decide +kernel

theorem bound_at_depth {k d : ℕ} (depth : k < 2^d) :
    k - (places k).card ≤ min (bill d) (11*d) := by
  by_cases tiny : d ≤ 64
  · obtain ⟨pos,low⟩ := short_fits d
    exact le_trans (le_min (quadratic_bound depth) (two_level_bound depth pos low))
      (small_lengths ⟨d,by omega⟩)
  obtain ⟨pos,low,le,sq⟩ := big d (by omega)
  have count := two_level_bound depth pos low
  have eq : 2*(d-2*Nat.clog 2 d)+4*tri (2*Nat.clog 2 d) ≤ bill d := by
    unfold tri bill
    have e : 2*Nat.clog 2 d*(2*Nat.clog 2 d+1) =
        4*(Nat.clog 2 d)^2+2*Nat.clog 2 d := by ring
    omega
  exact le_min (count.trans eq) ((count.trans eq).trans (by unfold bill;omega))

theorem logarithmic (k : ℕ) :
    k - (places k).card ≤ 2*(k.log2+1) + 8*(Nat.clog 2 (k.log2+1))^2 :=
  le_trans (bound_at_depth Nat.lt_log2_self) (min_le_left _ _)

theorem eleven_per_bit (k : ℕ) : k - (places k).card ≤ 11*(k.log2+1) :=
  le_trans (bound_at_depth Nat.lt_log2_self) (min_le_right _ _)

end Stripes.Density
