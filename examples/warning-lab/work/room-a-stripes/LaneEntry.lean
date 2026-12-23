import LaneTest
import DuoCeiling

noncomputable section
namespace Stripes.Lanes
open Run Stripes.Continue Deep Density Window.Settling

variable {k : ℕ}

def far : ℕ := 258+2^138

theorem shape258 : Shape 258 9 8 := ⟨by decide,by decide,by decide⟩

set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

/-- A single right child of index three determines the entire even
    entry at address 258. -/
theorem enter : symbol (atBit 1) far 139=3 :=
  third (c:=270) (h:=535) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem rule258 (even : k%2=0) : Named 258 138 (atBit 1) k :=
  shape258.named (by decide) (by decide) enter (even.trans (by decide))

theorem left_after : symbol (atBit 5) far 140=2 :=
  read_one (c:=272) (h:=537) (m:=1) (by decide) (by decide) (by decide)
    (linear_layer (by decide +kernel)) (by decide +kernel)

theorem transfer258 : Transfer (atBit 1) 258 9 8 138 :=
  continued shape258 (by decide) enter

theorem live258 (same : k%2^138=atBit 1) : Live k 258 9 8 138 1 1 :=
  initial transfer258 _ (by
    rw [show widthAt 138 1=138 by rfl,same];decide)

/-- The next pair of child indices is determined by one more bit. -/
theorem next_pair (same : k%2^138=atBit 1) :
    pairAt k 258 138 1 1=if k%2^139=atBit 5 then (2,2) else (1,1) := by
  have b := live258 (k:=atBit 5) (by decide)
  have r := reach_of_lt b.root (by decide : baseOrder 138 8+3*2 < 2^138)
  obtain ⟨u,v,rule⟩ := (b.band (r.earlier (by decide : 1 ≤ 2))).rule r
  have price : (pairAt (atBit 5) 258 138 1 1).1=2 := by
    simpa [pairAt,indexAt,addr,far] using left_after
  have start : (atBit 5)%2^(widthAt 138 1)=(atBit 5)%2^(widthAt 138 1) := rfl
  rw [rule.rule _ start] at price
  have both : u%2=v%2 ∧ highBits (atBit 5) (widthAt 138 1)%2=u%2 := by
    unfold outcome at price
    split_ifs at price <;> simp_all
  have low : k%2^(widthAt 138 1)=(atBit 5)%2^(widthAt 138 1) := by
    rw [show widthAt 138 1=138 by rfl,same];decide
  have mark : highBits k (widthAt 138 1)%2=u%2 ↔ k%2^139=atBit 5 := by
    rw [← both.2,low_bits,low_bits]
    have digit := (digit_agree low 1).symm
    rwa [show widthAt 138 1+1=139 by rfl,Nat.mod_eq_of_lt (by decide : atBit 5<2^139),
      pow_one] at digit
  rw [rule.rule _ low,outcome,ite_eq_left both.1]
  simp only [mark]

theorem after_price (same : k%2^138=atBit 1) :
    loss (cleared k) far 139=if k%2^139=atBit 5 then 0 else 2 := by
  have cost := (live258 same).balance
  have pair := next_pair same
  rw [costAtNode,show addr 258 138 1=far by simp [addr,far]] at cost
  change loss (cleared k) far 139 + (pairAt k 258 138 1 1).1 +
    (pairAt k 258 138 1 1).2=4 at cost
  rw [pair] at cost
  split_ifs at cost ⊢ <;> simp only at cost <;> omega

end Stripes.Lanes
