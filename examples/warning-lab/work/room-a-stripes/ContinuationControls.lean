import MirrorFrequency
import RunTrail

noncomputable section
namespace Stripes.Continue
open Density Frequency Run
open Window.Settling (cleared)

variable {k b a d c h m : ℕ}

/-- Verify an individual label directly, with no transfer in the
    allowance variable. The cutoff must precede the address. -/
theorem read_one (lo : a < 2^d) (far : c < a) (le : c ≤ k)
    (layer : Layer (onDisk a d (segment k c)) h m)
    (paid : h+d ≤ totalCost a d c+c) : symbol k a d=m+1 := by
  have flow := same_symbol lo (ready_of_layer layer paid) le
  rw [layer.degree,show samples c a d=0 by rw [samples,ite_eq_right far.not_ge]] at flow
  have := symbol_eq (k:=k) lo
  omega

theorem third (lo : a < 2^d) (far : c < a) (le : c ≤ k)
    (test : quadratic k a d c h || small k a d c h 0 1 1 0)
    (paid : h+d ≤ totalCost a d c+c) : symbol k a d=3 := by
  apply read_one (m:=2) lo far le _ paid
  rw [Bool.or_eq_true] at test
  rcases test with plain|extra
  · exact quadratic_layer plain
  · exact mixed_layer extra

theorem continued (g : Shape a b c) (lo : a < 2^d)
    (high : symbol k (a+2^d) (d+1)=3) : Transfer k a b c d :=
  ⟨g,(g.transferred lo high).1,high⟩

theorem ten : Transfer k 10 4 3 7 ↔ k%128=59 ∨ k%128=78 := by
  have ready : symbol k (10+2^7) (7+1)=3 ↔ k%128=59 ∨ k%128=78 := by
    by_cases even : k%2=0
    · rw [(ten_even even).2.1];omega
    rw [(ten_odd (by omega : k%2=1)).2.1];omega
  exact ⟨fun t => ready.mp t.triple,fun h =>
    continued ⟨by decide,by decide,by decide⟩ (by decide) (ready.mpr h)⟩

theorem eighteen : Transfer k 18 5 4 12 ↔ k%4096=2036 ∨ k%4096=2077 := by
  have ready : symbol k (18+2^12) (12+1)=3 ↔ k%4096=2036 ∨ k%4096=2077 := by
    by_cases even : k%2=0
    · rw [(eighteen_even even).2.1];omega
    rw [(eighteen_odd (by omega : k%2=1)).2.1];omega
  exact ⟨fun t => ready.mp t.triple,fun h =>
    continued ⟨by decide,by decide,by decide⟩ (by decide) (ready.mpr h)⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem controls_ten :
    leftIndex 59 10 7=3 ∧ rightIndex 443 10 7=3 ∧
    leftIndex 78 10 7=3 ∧ rightIndex 462 10 7=3 := by
  have trial (x a : ℕ) (fit : 16 ≤ x) (lo : a < 2^9) (early : 16 < a)
      (pass : quadratic x a 9 16 26 || small x a 9 16 26 0 1 1 0)
      (fee : 26+9 ≤ totalCost a 9 16+16) : symbol x a 9=3 :=
    third lo early fit pass fee
  exact ⟨trial 59 138 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    trial 443 394 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    trial 78 138 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    trial 462 394 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩

theorem controls_eighteen :
    leftIndex 10228 18 12=3 ∧ rightIndex 14324 18 12=3 ∧
    leftIndex 10269 18 12=3 ∧ rightIndex 14365 18 12=3 := by
  have trial (x a : ℕ) (fit : 25 ≤ x) (lo : a < 2^14) (early : 25 < a)
      (pass : quadratic x a 14 25 43 || small x a 14 25 43 0 1 1 0)
      (fee : 43+14 ≤ totalCost a 14 25+25) : symbol x a 14=3 :=
    third lo early fit pass fee
  exact ⟨trial 10228 4114 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    trial 14324 12306 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    trial 10269 4114 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    trial 14365 12306 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩

end Stripes.Continue
