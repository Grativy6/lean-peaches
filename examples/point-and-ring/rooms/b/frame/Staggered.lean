import AllPeaks

/-! Room B client of Room A's three-circle certificate. In this file
angles are turns. Costs, twice-error spans and slope use A's normalization. -/
noncomputable section
namespace RingLab.Probe.Band

variable {I J K : Type}
variable {A A' : Array I} {B B' : Array J} {C C' : Array K}

def turnAll (r : Circle) (A : Array I) : Array I :=
  ⟨fun i => A.p i+r,A.a,A.pos⟩

theorem turned_loss (r : Circle) (A : Array I) (i : I) (z : Circle) :
    loss (turnAll r A) i (z+r)=loss A i z := by
  simp only [loss,turnAll,dist_add_right]

theorem turned_cover (r : Circle) (d : ℝ) :
    Covers (turnAll r A) (turnAll r B) d ↔ Covers A B d := by
  constructor
  · intro test z
    obtain ⟨i,j,ok⟩ := test (z+r)
    exact ⟨i,j,by rwa [turned_loss,turned_loss] at ok⟩
  · intro test y
    obtain ⟨i,j,ok⟩ := test (y-r)
    refine ⟨i,j,?_⟩
    rw [←sub_add_cancel y r,turned_loss,turned_loss]
    exact ok

theorem price_same [Fintype I] [Fintype J] [Fintype K] (r : Circle) :
    cost (turnAll r A) (turnAll r B) (turnAll r C)=cost A B C := rfl

theorem certificate_same [Fintype I] (r : Circle) :
    Certifies (turnAll r A) (turnAll r B) (turnAll r C) ↔ Certifies A B C := by
  rw [equivalent,equivalent,turned_cover,turned_cover]

/-- Spend a reduction of each error span on its positioning uncertainty.
A shared rotation r costs nothing. The remaining errors can vary by point. -/
def Within (r : Circle) (A A' : Array I) :=
  ∀ i, A'.a i+4*dist (A'.p i) (A.p i+r) ≤ A.a i

theorem Within.bound {r : Circle} (h : Within r A A') (i : I) (y : Circle) :
    loss A' i y ≤ loss (turnAll r A) i y := by
  simp only [loss,turnAll]
  linarith [h i,dist_triangle (A'.p i) (A.p i+r) y]

theorem retain_cover {d : ℝ} {r : Circle} (a : Within r A A') (b : Within r B B')
    (ok : Covers A B d) : Covers A' B' d := by
  intro y
  obtain ⟨i,j,good⟩ := (turned_cover r d).mpr ok y
  exact ⟨i,j,lt_of_le_of_lt (add_le_add (a.bound i y) (b.bound j y)) good⟩

theorem retain_certificate [Fintype I] {r : Circle}
    (a : Within r A A') (b : Within r B B') (c : Within r C C')
    (ok : Certifies A B C) : Certifies A' B' C' := by
  obtain ⟨outer,inner⟩ := equivalent.mp ok
  exact equivalent.mpr ⟨retain_cover a b outer,retain_cover a c inner⟩

#print axioms certificate_same
#print axioms price_same
#print axioms retain_certificate

end RingLab.Probe.Band
