import clients.ListRow

/-! A reusable rational upper count for the same-height estimate.
Each tick is a strict upward rounding. -/
namespace CleanPeaches.ListRow.Data
open Horizontal MovingScale

def gap (x : Data) (k : ℕ) := FiniteRadius.gap (amount x.positive k) (x.negativePart k)

def tick (x : Data) (a scale k : ℕ) :=
  scale * x.gap k * (FiniteRadius.gap (a^2) (k+1) + 1) /
    (a*x.den*k*(k+1)*(k+2)) + 1

def tally (x : Data) (a scale : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally x a scale k + tick x a scale (k+1)

theorem total (x : Data) (a scale n : ℕ) :
    tally x a scale n = ∑ i ∈ Finset.range n, tick x a scale (i+1) := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,Finset.sum_range_succ]

theorem tick_le {x : Data} (ok : x.ready) {a k : ℕ} (ap : 0 < a) (kp : 0 < k)
    (scale : ℕ) : (scale:ℝ) * (|(x.running k:ℝ)| * rate a k) ≤ (x.tick a scale k:ℝ) := by
  have dp := ok.2.2.1
  have h := Nat.lt_mul_div_succ (scale * x.gap k * (FiniteRadius.gap (a^2) (k+1) + 1))
    (by positivity : 0 < a*x.den*k*(k+1)*(k+2))
  have q : (scale:ℝ) * x.gap k * ((FiniteRadius.gap (a^2) (k+1):ℝ) + 1) ≤
      ((a:ℝ)*x.den*k*(k+1)*(k+2)) * (x.tick a scale k:ℝ) := by
    unfold tick
    exact_mod_cast h.le
  have eq : |(a:ℝ)^2 - ((k:ℝ)+1)| = (FiniteRadius.gap (a^2) (k+1):ℝ) := by
    have e := AbelCounter.gap_eq (a^2) (k+1)
    rw [Nat.cast_pow,Nat.cast_add_one] at e
    exact e
  rw [running,AbelCounter.primitive_abs,rate,eq]
  unfold gap at q
  field_simp
  linarith only [q]

theorem charge_le {x : Data} (ok : x.ready) {a scale n t : ℕ} (ap : 0 < a) (sp : 0 < scale)
    (eq : tally x a scale n ≤ t) : charge x.running a n ≤ (t:ℝ)/scale := by
  rw [le_div_iff₀' (by positivity)]
  refine le_trans ?_ (Nat.cast_le.mpr eq)
  rw [total,Nat.cast_sum,charge,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Nat.cast_add_one] using tick_le ok ap (Nat.succ_pos i) scale

def priceQ (x : Data) (a scale n t : ℕ) : ℚ :=
  (t:ℚ)/scale + ((x.ceiling:ℚ)/x.den / a)/(n+1)

theorem trial {x : Data} (ok : x.ready) {a scale n t : ℕ} (ap : 0 < a) (sp : 0 < scale)
    (stop : a^2 ≤ n) (eq : tally x a scale n ≤ t) :
    ∃ z : Trial, z.a = a ∧ z.cost ≤ (x.priceQ a scale n t:ℝ) := by
  obtain ⟨row,fit⟩ := x.row ok
  refine ⟨⟨row,x.running,a,(x.ceiling:ℝ)/x.den,n,by exact_mod_cast ap,
    by exact_mod_cast stop,fit,x.bound ok⟩,rfl,?_⟩
  change price x.running a ((x.ceiling:ℝ)/x.den) n ≤ _
  unfold price priceQ
  push_cast
  exact add_le_add_left (charge_le ok ap sp eq) _

end CleanPeaches.ListRow.Data
