import TwoAddresses

noncomputable section
namespace Stripes.Run
open Density Frequency Flow Window.Settling

variable {k : ℕ}

theorem ten_even (even : k%2=0) : Named 10 7 78 k := by
  have g : Shape 10 4 3 := ⟨by decide,by decide,by decide⟩
  apply g.named (by decide) (by decide) _ (by simpa using even)
  exact observed_index (b:=78) (a:=138) (d:=8) (e:=8) (c:=13) (h:=21) (m:=2)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

theorem ten_odd (odd : k%2=1) : Named 10 7 59 k := by
  have g : Shape 10 4 3 := ⟨by decide,by decide,by decide⟩
  apply g.named (by decide) (by decide) _ (by simpa using odd)
  exact observed_index (b:=59) (a:=138) (d:=8) (e:=8) (c:=13) (h:=21) (m:=2)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

theorem eighteen_even (even : k%2=0) : Named 18 12 2036 k := by
  have g : Shape 18 5 4 := ⟨by decide,by decide,by decide⟩
  apply g.named (by decide) (by decide) _ (by simpa using even)
  exact observed_index (b:=2036) (a:=4114) (d:=13) (e:=13) (c:=22) (h:=40) (m:=2)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

theorem eighteen_odd (odd : k%2=1) : Named 18 12 2077 k := by
  have g : Shape 18 5 4 := ⟨by decide,by decide,by decide⟩
  apply g.named (by decide) (by decide) _ (by simpa using odd)
  exact observed_index (b:=2077) (a:=4114) (d:=13) (e:=13) (c:=22) (h:=40) (m:=2)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

/-- The last discrepancy in the old census first transfers at 18,
    then loses at the right child, on an entire 14-bit input class. -/
theorem after_2036 (rem : k%2^14=2036) :
    Seed k 18 12 ∧ Stripes.loss (cleared k) 18 12=0 ∧
    symbol k 4114 13=3 ∧ Stripes.loss (cleared k) 4114 13=2 := by
  have even : k%2=0 := by omega
  have rule := eighteen_even even
  have seed := (rule.1 12).mpr ⟨rfl,by omega⟩
  have high : symbol k 4114 13=3 := rule.2.1.mpr (by omega)
  have no := rule.2.2 12 (by decide)
  have left := observed_index (k:=k) (a:=4114) (d:=14) (c:=24) (h:=42) (m:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) rem
  have right := observed_index (k:=k) (a:=12306) (d:=14) (c:=23) (h:=40) (m:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) rem
  have h := balance k (by decide : 4114 < 2^13)
  change Stripes.loss (cleared k) 4114 13+symbol k 4114 14+symbol k 12306 14 =
    symbol k 4114 13+1 at h
  exact ⟨seed,by split at no <;> omega,high,by omega⟩

end Stripes.Run
