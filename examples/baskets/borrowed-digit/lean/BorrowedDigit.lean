import TenReports
namespace BorrowedDigit
open Lean.Grind Std TenGuard TenReports
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]



def Compatible (g i : Zed) (a : XY K) :=
  ∃ f j : Zed, reported g (trillion*rawX i) (den i) f ∧
    reported g (trillion*rawY i) (den i) j ∧
    InsideScaled g f (x a) ∧ InsideScaled g j (y a)

def Five (g : Zed) (p q r s t : XY K) :=
  Compatible g 58 p ∧ Compatible g 1724 q ∧ Compatible g 5234 r ∧ Compatible g 8281 s ∧ Compatible g 9942 t

theorem containment_law (g i : Zed) (a : XY K) (center : XY Zed)
    (pos : 1≤g) (cal : reference i center) (h : Compatible g i a) :
    inside (fineBox center) a := by
  obtain ⟨f,j,fx,jy,v,w⟩ := h
  obtain ⟨a1,a2⟩ := band_law _ _ _ _ _ cal.1 fx pos
  obtain ⟨b1,b2⟩ := band_law _ _ _ _ _ cal.2 jy pos
  exact ⟨scale_band _ _ _ _ pos a1 a2 v,scale_band _ _ _ _ pos b1 b2 w⟩

theorem refinement_law (g : Zed) (p q r s t : XY K) (pos : 1≤g)
    (h : Five g p q r s t) : Certified p q r s t := by
  obtain ⟨a,b,c,d,e⟩ := reference_law
  obtain ⟨u,v,w,z,k⟩ := h
  exact cover_law .leaf (show checkSplit .leaf (fineBox centerp) (fineBox centerq)
      (fineBox centerr) (fineBox centers) (fineBox centert) = true from whole_law)
    (containment_law _ _ _ _ pos a u) (containment_law _ _ _ _ pos b v)
    (containment_law _ _ _ _ pos c w) (containment_law _ _ _ _ pos d z)
    (containment_law _ _ _ _ pos e k)

theorem twelve_law (k : Nat) (p q r s t : XY K)
    (h : Five (tenPow k) p q r s t) : Certified p q r s t :=
  refinement_law _ _ _ _ _ _ (decimal_law k).1 h


-- At ten places, each unit of the last decimal becomes sixteen coordinate units.
-- A strict nearest integer also excludes any other weak nearest integer.
theorem unique_report_law (n d f c : Int) (s : strictRound n d c)
    (w : reported 1 n d f) : f=c := by
  have both := band_law _ _ _ _ _ s w (by decide)
  change 2*1*(c-1) ≤ 2*f-1 ∧ 2*f+1 ≤ 2*1*(c+1) at both
  omega

def AtTen (i : Zed) (a : XY K) :=
  ∃ f : XY Zed, reported 1 (tenScale*rawX i) (den i) (zx f) ∧
    reported 1 (tenScale*rawY i) (den i) (zy f) ∧ inside (tenBox f) a

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem fixed_box_law (i : Zed) (a : XY K) (c : XY Zed)
    (near : bothI (strictRound (tenScale*rawX i) (den i) (zx c))
                  (strictRound (tenScale*rawY i) (den i) (zy c))) :
    AtTen i a ↔ inside (tenBox c) a := by
  constructor
  · rintro ⟨f,h,k,b⟩
    have ex := unique_report_law _ _ _ _ near.1 h
    have ey := unique_report_law _ _ _ _ near.2 k
    have eq : f=c := Prod.ext ex ey
    exact eq ▸ b
  · intro b
    refine ⟨c,?_,?_,b⟩
    · unfold reported weakI;rw [Int.one_mul];exact Int.le_of_lt near.1
    · unfold reported weakI;rw [Int.one_mul];exact Int.le_of_lt near.2

def Taken (i j k l m : Zed) (p q r s t : XY K) :=
  AtTen i p ∧ AtTen j q ∧ AtTen k r ∧ AtTen l s ∧ AtTen m t

def Boxes (p q r s t : XY K) :=
  inside (tenBox readp) p ∧ inside (tenBox readq) q ∧ inside (tenBox readr) r ∧
    inside (tenBox reads) s ∧ inside (tenBox readt) t

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem ten_boxes_law (p q r s t : XY K) :
    Taken 58 1724 5234 8281 9942 p q r s t ↔ Boxes p q r s t := by
  obtain ⟨a,b,c,d,e⟩ := ten_law
  unfold Taken
  rw [fixed_box_law _ _ _ a,fixed_box_law _ _ _ b,fixed_box_law _ _ _ c,
    fixed_box_law _ _ _ d,fixed_box_law _ _ _ e]
  exact Iff.rfl

theorem ten_fit_law (p q r s t : XY K) (h : Taken 58 1724 5234 8281 9942 p q r s t) :
    Certified p q r s t := by
  obtain ⟨a,b,c,d,e⟩ := (ten_boxes_law _ _ _ _ _).mp h
  exact cover_law partition (show checkSplit partition (tenBox readp) (tenBox readq)
    (tenBox readr) (tenBox reads) (tenBox readt) = true from TenReports.leaf_law) a b c d e

def Forces (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (i j k l m : Zed) :=
  0 ≤ i ∧ i < j ∧ j < k ∧ k < l ∧ l < m ∧ m ≤ 10000 ∧
  ∀ p q r s t : XY K, Taken i j k l m p q r s t → Certified p q r s t

theorem schedule_exists_law (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] :
    ∃ i j k l m : Zed, Forces K i j k l m :=
  ⟨58,1724,5234,8281,9942,by decide,by decide,by decide,by decide,by decide,by decide,ten_fit_law⟩

def FourCases (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (n : Nat) :=
   (n < 10 ∧ samePrint (tenPow n) ∧ RivalsLaw) ∨
   (n = 10 ∧ ScheduleLaw ∧ Forces K 58 1724 5234 8281 9942) ∨
   (n = 11 ∧ samePrint (tenPow n) ∧ RivalsLaw) ∨
   (12 ≤ n ∧ ∃ k, n = 12+k ∧ tenPow n = trillion*tenPow k ∧
     ∀ p q r s t : XY K, Five (tenPow k) p q r s t → Certified p q r s t)

theorem precision_law (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (n : Nat) : FourCases K n := by
  by_cases h : n<10
  · exact Or.inl ⟨h,coarse_law n h,rivals_law⟩
  by_cases j : n=10
  · exact Or.inr (Or.inl ⟨j,schedule_law,by decide,by decide,by decide,by decide,by decide,by decide,ten_fit_law⟩)
  by_cases k : n=11
  · subst n;exact Or.inr (Or.inr (Or.inl ⟨rfl,reversal_law,rivals_law⟩))
  have eq : n=12+(n-12) := by omega
  exact Or.inr (Or.inr (Or.inr ⟨by omega,n-12,eq,by rw [← (decimal_law (n-12)).2,← eq], twelve_law _⟩))
end BorrowedDigit
