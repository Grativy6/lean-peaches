import Reports
namespace Precision
open Lean.Grind Std Guard Reports
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]



def Compatible (g i : Zed) (a : XY K) :=
  ∃ f j : Zed, reported g (trillion*rawX i) (den i) f ∧
    reported g (trillion*rawY i) (den i) j ∧
    InsideScaled g f (x a) ∧ InsideScaled g j (y a)

def Five (g : Zed) (p q r s t : XY K) :=
  Compatible g 0 p ∧ Compatible g 1 q ∧ Compatible g 2 r ∧ Compatible g 3 s ∧ Compatible g 4 t

theorem containment_law (g i : Zed) (a : XY K) (center : XY Zed)
    (pos : 1≤g) (cal : reference i center) (h : Compatible g i a) :
    inside center a := by
  obtain ⟨f,j,fx,jy,v,w⟩ := h
  obtain ⟨a1,a2⟩ := band_law _ _ _ _ _ cal.1 fx pos
  obtain ⟨b1,b2⟩ := band_law _ _ _ _ _ cal.2 jy pos
  exact ⟨scale_band _ _ _ _ pos a1 a2 v,scale_band _ _ _ _ pos b1 b2 w⟩

theorem refinement_law (g : Zed) (p q r s t : XY K) (pos : 1≤g)
    (h : Five g p q r s t) : Certified p q r s t := by
  obtain ⟨a,b,c,d,e⟩ := reference_law
  obtain ⟨u,v,w,z,k⟩ := h
  apply guard_law
  exact ⟨containment_law _ _ _ _ pos a u,containment_law _ _ _ _ pos b v,
     containment_law _ _ _ _ pos c w,containment_law _ _ _ _ pos d z,
     containment_law _ _ _ _ pos e k⟩

theorem twelve_law (k : Nat) (p q r s t : XY K)
    (h : Five (tenPow k) p q r s t) : Certified p q r s t :=
  refinement_law _ _ _ _ _ _ (decimal_law k).1 h

def RivalPair := RivalsLaw
def SharpAt (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (n : Nat) :=
   (n < 12 ∧ samePrint (tenPow n) ∧ RivalPair) ∨
   (12 ≤ n ∧ ∃ k, n = 12+k ∧ tenPow n = trillion*tenPow k ∧
     ∀ p q r s t : XY K, Five (tenPow k) p q r s t → Certified p q r s t)

theorem sharp_law (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (n : Nat) : SharpAt K n := by
  by_cases h : n<12
  · exact Or.inl ⟨h,coarse_law n h,rivals_law⟩
  · have eq : n=12+(n-12) := by omega
    exact Or.inr ⟨by omega,n-12,eq,by rw [← (decimal_law (n-12)).2,← eq], twelve_law _⟩
end Precision
