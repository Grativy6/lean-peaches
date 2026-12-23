import CostShortcut

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

/-- Both costs and both depths from one small allowance on the even
    side. Only e digits and m+1 terms are verified. -/
theorem ticket_pair (p : Prefix A a n)
    (even : k%2=0) (pass : ticket A k e m u)
    (carry : ((Ico 1 e).filter (fun j => 2^j ≤ A%2^j+(k-A)%2^j)).card=t) :
    ∃ x y,
      Row A (start a 0) (rate a 0) x (A+t) (atLevel (A+t) (rate a 0)) (length (A+t) (rate a 0)) ∧
      Row A (start a 1) (rate a 1) y (A+t) (atLevel (A+t) (rate a 1)) (length (A+t) (rate a 1)) := by
  obtain ⟨C,D,W,D',W',x,y,l,h,_⟩ := p.rows
  have same := even.trans (p.info (by decide : 0 < 2)).2.2.1.symm
  have bill := from_ticket l.toChoice same pass carry
  subst C
  rw [← l.depth,← l.width,← h.depth,← h.width]
  exact ⟨_,_,l,h⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem first_large :
    ∃ x y, Row 1099511627914 518222 2 x 1099511627920 549755813959 549755813963 ∧
      Row 1099511627914 6203 (-2) y 1099511627920 549755813961 549755813961 := by
  have p : Prefix 1099511627914 138 41 := ⟨by decide,by decide,by decide⟩
  exact ticket_pair (k:=5168356649038) (e:=43) (m:=80) (u:=82) (t:=6) p
    (by decide) (by unfold ticket;decide +kernel) (by decide +kernel)

theorem second_large :
    ∃ x y, Row 1099511628170 122318 (-1) x 1099511628170 549755814085 549755814087 ∧
      Row 1099511628170 402363 (-2) y 1099511628170 549755814086 549755814086 := by
  have p : Prefix 1099511628170 394 41 := ⟨by decide,by decide,by decide⟩
  exact ticket_pair (k:=1697084726734) (e:=41) (m:=78) (u:=81) (t:=0) p
    (by decide) (by unfold ticket;decide +kernel) (by decide +kernel)

theorem third_large :
    ∃ x y, Row 1099511628426 234062 (-1) x 1099511628432 549755814216 549755814218 ∧
      Row 1099511628426 290875 (-2) y 1099511628432 549755814217 549755814217 := by
  have p : Prefix 1099511628426 650 41 := ⟨by decide,by decide,by decide⟩
  exact ticket_pair (k:=2358490927694) (e:=42) (m:=79) (u:=81) (t:=6) p
    (by decide) (by unfold ticket;decide +kernel) (by decide +kernel)

end Stripes.Lifted
