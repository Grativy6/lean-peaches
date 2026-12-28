import TimedReports
namespace Timing
open Lean.Grind Std TimedGuard TimedReports
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]



def Compatible (g i : Zed) (a : XY K) :=
  ∃ f j : Zed, reported g (trillion*rawX i) (den i) f ∧
    reported g (trillion*rawY i) (den i) j ∧
    InsideScaled g f (x a) ∧ InsideScaled g j (y a)

def Five (g : Zed) (p q r s t : XY K) :=
  Compatible g 0 p ∧ Compatible g 125 q ∧ Compatible g 444 r ∧ Compatible g 828 s ∧ Compatible g 1000 t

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
  apply guard_law true
  exact ⟨containment_law _ _ _ _ pos a u,containment_law _ _ _ _ pos b v,
     containment_law _ _ _ _ pos c w,containment_law _ _ _ _ pos d z,
     containment_law _ _ _ _ pos e k⟩

theorem twelve_law (k : Nat) (p q r s t : XY K)
    (h : Five (tenPow k) p q r s t) : Certified p q r s t :=
  refinement_law _ _ _ _ _ _ (decimal_law k).1 h


-- At eleven places the geometry is in half-units of the last decimal.
-- A strict nearest integer also excludes any other weak nearest integer.
theorem unique_report_law (n d f c : Int) (s : strictRound n d c)
    (w : reported 1 n d f) : f=c := by
  have both := band_law _ _ _ _ _ s w (by decide)
  change 2*1*(c-1) ≤ 2*f-1 ∧ 2*f+1 ≤ 2*1*(c+1) at both
  omega

def AtEleven (i : Zed) (a : XY K) :=
  ∃ f : XY Zed, reported 1 (100000000000*rawX i) (den i) (zx f) ∧
    reported 1 (100000000000*rawY i) (den i) (zy f) ∧ inside (twice f) a

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem fixed_box_law (i : Zed) (a : XY K) (c : XY Zed)
    (near : bothI (strictRound (100000000000*rawX i) (den i) (zx c))
                  (strictRound (100000000000*rawY i) (den i) (zy c))) :
    AtEleven i a ↔ inside (twice c) a := by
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

def Taken (i j k : Zed) (p q r s t : XY K) :=
  AtEleven 0 p ∧ AtEleven i q ∧ AtEleven j r ∧ AtEleven k s ∧ AtEleven 1000 t

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem eleven_boxes_law (p q r s t : XY K) :
    Taken 125 444 828 p q r s t ↔ inEnvelope false p q r s t := by
  obtain ⟨a,b,c,d,e⟩ := eleven_law
  unfold Taken
  rw [fixed_box_law _ _ _ a,fixed_box_law _ _ _ b,fixed_box_law _ _ _ c,
    fixed_box_law _ _ _ d,fixed_box_law _ _ _ e]
  exact Iff.rfl

theorem eleven_fit_law (p q r s t : XY K) (h : Taken 125 444 828 p q r s t) :
    Certified p q r s t :=
  guard_law false _ _ _ _ _ ((eleven_boxes_law _ _ _ _ _).mp h)

def Forces (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (i j k : Zed) :=
  0 < i ∧ i < j ∧ j < k ∧ k < 1000 ∧
  ∀ p q r s t : XY K, Taken i j k p q r s t → Certified p q r s t

theorem schedule_exists_law (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] :
    ∃ i j k : Zed, Forces K i j k :=
  ⟨125,444,828,by decide,by decide,by decide,by decide,eleven_fit_law⟩

def SharpAt (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (n : Nat) :=
   (n < 11 ∧ samePrint (tenPow n) ∧ RivalsLaw) ∨
   (n = 11 ∧ ScheduleLaw ∧ Forces K 125 444 828) ∨
   (12 ≤ n ∧ ∃ k, n = 12+k ∧ tenPow n = trillion*tenPow k ∧
     ∀ p q r s t : XY K, Five (tenPow k) p q r s t → Certified p q r s t)

theorem sharp_law (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (n : Nat) : SharpAt K n := by
  by_cases h : n<11
  · exact Or.inl ⟨h,coarse_law n h,rivals_law⟩
  by_cases j : n=11
  · exact Or.inr (Or.inl ⟨j,schedule_law,by decide,by decide,by decide,by decide,eleven_fit_law⟩)
  have eq : n=12+(n-12) := by omega
  exact Or.inr (Or.inr ⟨by omega,n-12,eq,by rw [← (decimal_law (n-12)).2,← eq], twelve_law _⟩)
end Timing
