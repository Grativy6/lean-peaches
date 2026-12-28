import LongerView

/- Discharge both upper-estimate families at their actual scales. -/
namespace SquareView
open LongerView Window.Warning Window.Beyond Earlier Filter
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

theorem supplied : data ∧ lastBound := ⟨Earlier.count_input,Earlier.high_input⟩

theorem distances (k n : ℕ) (pos : 0<k) (hit : Extra n k) (late : n≠2*k+1) :
    3*(k+1)<n ∧ k^2<58905625000000*n ∧
      (2^511≤n ∨ Earlier.ticket 58905625000000 512≤k → k^2<144*n) := by
  have h : extra k n := ⟨pos,hit,late⟩
  obtain ⟨past,less⟩ := short_law supplied.1 k n h
  exact ⟨past,less,moving_law supplied.1 k n h⟩

theorem all_scales (t k n : ℕ) (big : Earlier.start t≤k) (small : n≤t*k^2) :
    Extra n k ↔ n=2*k+1 :=
  ready_law supplied.1 supplied.2 t k n big small

theorem bounded (t : ℕ) :
    {p : ℕ × ℕ | p.2≤t*p.1^2 ∧ Extra p.2 p.1 ∧ p.2≠2*p.1+1}.Finite := by
  apply ((Set.finite_Iio (Earlier.start t)).prod
    (Set.finite_Iic (t*(Earlier.start t-1)^2))).subset
  rintro ⟨k,n⟩ ⟨le,hit,skip⟩
  exact confined_law supplied.1 supplied.2 t k n hit skip le

theorem eventual (t : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ n≤t*k^2, (Extra n k ↔ n=2*k+1) :=
  Earlier.envelope t

end SquareView
