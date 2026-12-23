import MinimumWidth
import HalfTrillion

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

theorem widths394 (e : ℕ) :
    (faithful 394 0 e ↔ 199 ≤ e) ∧ (faithful 394 1 e ↔ 200 ≤ e) := by
  obtain ⟨x,y,l,r,_⟩ := at394
  have p := straight (by decide : 394=138 ∨ 394=394 ∨ 394=650)
  have left : Row 394 (start 394 0) (rate 394 0) x 394 197 199 := l
  have right : Row 394 (start 394 1) (rate 394 1) y 394 198 198 := r
  rw [left.minimum p (by decide),right.minimum p (by decide)]
  norm_num [needed,rate]

theorem widths650 (e : ℕ) :
    (faithful 650 0 e ↔ 331 ≤ e) ∧ (faithful 650 1 e ↔ 329 ≤ e) := by
  obtain ⟨x,y,l,r,_⟩ := at650
  have p := straight (by decide : 650=138 ∨ 650=394 ∨ 650=650)
  have left : Row 650 (start 650 0) (rate 650 0) x 655 328 329 := l
  have right : Row 650 (start 650 1) (rate 650 1) y 655 328 329 := r
  rw [left.minimum p (by decide),right.minimum p (by decide)]
  norm_num [needed,rate]

theorem large_widths (e : ℕ) :
    (faithful 1099511628170 0 e ↔ 549755814087 ≤ e) ∧
    (faithful 1099511628170 1 e ↔ 549755814088 ≤ e) := by
  obtain ⟨x,y,l,r⟩ := second_large
  have p : Prefix 1099511628170 394 41 := ⟨by decide,by decide,by decide⟩
  have left : Row 1099511628170 (start 394 0) (rate 394 0)
      x 1099511628170 549755814085 549755814087 := l
  have right : Row 1099511628170 (start 394 1) (rate 394 1)
      y 1099511628170 549755814086 549755814086 := r
  rw [left.minimum p (by decide),right.minimum p (by decide)]
  norm_num [needed,rate]

/-- There is no common fixed width for these addresses, even if
    the family, the actual address and the parity are supplied. -/
theorem grows (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2)
    (e : ℕ) (long : 40 ≤ n) (more : e ≤ n) :
    ¬faithful (headAt a n) r e := by
  have p : Prefix (headAt a n) a n := ⟨long,base,rfl⟩
  obtain ⟨C,D,W,x,row⟩ := (p.window bit).classify
  rw [row.minimum p bit]
  have := p.extra
  have := row.toChoice.prices
  have := row.toChoice.large
  have := p.info bit
  unfold needed
  split <;> omega

end Stripes.Lifted
