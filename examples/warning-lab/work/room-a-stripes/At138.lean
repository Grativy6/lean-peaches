import SeparationPrice
import EarlyDivision

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds Stripes.Continue Deep Window.Settling

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

theorem ten_shape : Shape 10 4 3 := ⟨by decide,by decide,by decide⟩

theorem first_cap (k : ℕ) : symbol k 138 8 ≤ 3 := by
  have cap := ten_shape.cap (by decide : 10 < 2^7) k
  have charge := Flow.balance k (by decide : 10 < 2^7)
  change loss (cleared k) 10 7+symbol k 10 8+symbol k 138 8=symbol k 10 7+1 at charge
  omega

theorem from_ten (pos : 1 ≤ m) (enough : 3 ≤ symbol k 138 (7+m)) :
    Live k 10 4 3 7 m 1 := by
  have initial := first_cap k
  have cap := stay_left (by decide : 4 ≤ 8) (by decide : 138 < 2^8) (by omega : 8 ≤ 7+m) k
  have first : symbol k (10+2^7) (7+1)=3 := by
    change symbol k 138 8=3
    omega
  have bound : 1 < 2^m := (show 1 < (2:ℕ)^1 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) pos)
  exact ⟨continued ten_shape (by decide) first,by decide,bound,
    show symbol k 138 (7+m)=3 by omega⟩

theorem even_stop :
    Live 518222 10 4 3 7 6 1 ∧ indexAt 518222 10 7 7 1=2 :=
  ⟨(stops_early (by decide : 518222%2^19=518222)).1,
    congrArg Prod.fst (stops_early (by decide : 518222%2^19=518222)).2⟩

theorem odd_stop :
    Live 59 10 4 3 7 2 1 ∧ indexAt 59 10 7 3 1=2 :=
  ⟨⟨ten.mpr (by decide),by decide,by decide,by simpa [indexAt,addr,leftIndex] using controls_ten.1⟩,
    sample59⟩

theorem early_budget (le : m ≤ 7) : Reach 7 3 m 127 :=
  ⟨by decide,by decide,by unfold baseOrder;omega⟩

theorem equal_base (s : Live b 10 4 3 7 m 1) (z : Live k 10 4 3 7 m 1)
    (parity : b%2=k%2) : b%2^7=k%2^7 := by
  have := ten.mp s.root
  have := ten.mp z.root
  omega

theorem capped (s : Live b 10 4 3 7 m 1) (le : m+1 ≤ 7)
    (done : indexAt b 10 7 (m+1) 1=2) (parity : b%2=k%2) (late : 7+(m+1) ≤ q) :
    symbol k 138 q ≤ 2 := by
  have old := s.pos
  have down := stay_left (by omega : 4 ≤ 7+m)
    ((by decide : 138 < 2^8).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    (by omega : 7+m ≤ q) k
  by_contra! high
  have other := from_ten old (by omega : 3 ≤ symbol k 138 (7+m))
  have eq := no_more_three s (early_budget le) done other (equal_base s other parity)
  have hi : 138 < 2^(7+(m+1)) := (by decide : 138 < 2^8).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact high.not_ge ((stay_left (by omega) hi late k).trans eq)

theorem cap138 (k : ℕ) (late : 14 ≤ q) : symbol k 138 q ≤ 2 := by
  by_cases even : k%2=0
  · exact capped even_stop.1 (by decide) even_stop.2 (by omega) late
  exact capped odd_stop.1 (by decide) odd_stop.2 (by omega) (by omega)

theorem order_from_stop (s : Live b 10 4 3 7 m 1) (le : m+1 ≤ 7)
    (done : indexAt b 10 7 (m+1) 1=2)
    (same : k%2^(widthAt 7 (m+1))=b%2^(widthAt 7 (m+1))) :
    Exact (moment 138 k 2) ((m:ℤ)-4) := by
  have reach := early_budget le
  have cover := s.band (reach.earlier (Nat.le_succ _))
  have cap : widthAt 7 m ≤ widthAt 7 (m+1) := by unfold widthAt;omega
  have live := cover k (trim cap same)
  have sameLeft := (congrArg Prod.fst (cover.pair reach same)).trans done
  have cost := separated live reach sameLeft
  rw [show (m:ℤ)-4=m-(3:ℕ)-1 by omega]
  exact cost

end Stripes.Reentry
