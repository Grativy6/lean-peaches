import At138
import ReturnDigits

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds Stripes.Continue Deep Window.Settling

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

def evenX : ℕ := 7699581298329487665230
def oddX : ℕ := 11189884633149093189691

theorem four_borrows (rem : k%4096=2126 ∨ k%4096=2107) : constantOrder k 138=142 := by
  have early : 138 ≤ k%2^12 := by omega
  have bill (i : ℕ) (small : 138 ≤ i%2^12) (eq : k%2^12=i%2^12)
      (ok : ((Ico 1 12).filter (fun j => 2^j ≤ 138%2^j+(i-138)%2^j)).card=4) :
      constantOrder k 138=142 := by
    rw [Reentry.charge,equal_cost early eq,Run.cost,borrow_cut small,ok]
    rfl
  rcases rem with l|r
  · exact bill 2126 (by decide) l (by decide +kernel)
  exact bill 2107 (by decide) r (by decide +kernel)

theorem even_cost : constantOrder evenX 138=142 :=
  four_borrows (by decide)

theorem odd_cost : constantOrder oddX 138=142 :=
  four_borrows (by decide)

theorem even_second (rem : k%2^19=evenX%2^19) : Exact (moment 138 k 2) 2 := by
  have eq := order_from_stop even_stop.1 (by decide) even_stop.2
    (k:=k) (rem.trans (by decide : evenX%2^19=518222%2^19))
  exact eq

theorem odd_second (rem : k%2^12=oddX%2^12) : Exact (moment 138 k 2) (-2) := by
  have known := trim (by decide : 11 ≤ 12) rem
  have eq := order_from_stop odd_stop.1 (by decide) odd_stop.2
    (k:=k) (known.trans (by decide : oddX%2^11=59%2^11))
  exact eq

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

/-- At each later depth only one representative and one right
    child need a polynomial calculation. -/
theorem even_sent : symbol evenX (138+2^70) (70+1)=3 :=
  third (c:=145) (h:=283) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem odd_sent : symbol oddX (138+2^72) (72+1)=3 :=
  third (c:=145) (h:=283) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem even_anchor : Anchor 138 3 70 19 74 evenX := by
  refine ⟨main_address,by decide,by decide,by decide,by decide,by decide,by decide,?_,
    fun k _ => cap138 k (by decide),?_,even_sent⟩
  · rw [even_cost];decide
  intro k rem
  rw [even_cost]
  exact even_second rem

theorem odd_anchor : Anchor 138 3 72 12 72 oddX := by
  refine ⟨main_address,by decide,by decide,by decide,by decide,by decide,by decide,?_,
    fun k _ => cap138 k (by decide),?_,odd_sent⟩
  · rw [odd_cost];decide
  intro k rem
  rw [odd_cost]
  exact odd_second rem

end Stripes.Reentry
