import ClockSigns
namespace FirstSlip
open Lean.Grind Std TenGuard TenReports BorrowedDigit ClockData ClockSigns
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]



def Live (i : Zed) (h : K) (c : XY Zed) :=
  0 < value (curve coordD i) h ∧
  ReportsAt coordX i (zx c) h ∧ ReportsAt coordY i (zy c) h

def Possible (d : K) (i : Zed) (c : XY Zed) :=
  ∃ h : K, -d≤h ∧ h≤d ∧ 0≤inject (nominal i)+h ∧ inject (nominal i)+h≤inject unitTime ∧ Live i h c

def PointAt (d : K) (i : Zed) (p : XY K) :=
  ∃ c : XY Zed, Possible d i c ∧ inside (tenBox c) p

def Safe (d : K) :=
  ∀ p q r s t : XY K,
    PointAt d 58 p → PointAt d 1724 q → PointAt d 5234 r →
    PointAt d 8281 s → PointAt d 9942 t → Certified p q r s t

theorem both_law (i : Zed) (p : XY Zed) (h : K)
    (hd : 0 < value (curve coordD i) h)
    (a : 0 < value (lowGap coordX i (zx p)) h) (b : 0 < value (highGap coordX i (zx p)) h)
    (c : 0 < value (lowGap coordY i (zy p)) h) (d : 0 < value (highGap coordY i (zy p)) h)
    (q : XY Zed) : Live i h q ↔ q=p := by
  have xeq := ClockSigns.unique_law _ _ _ (zx q) _ hd a b
  have yeq := ClockSigns.unique_law _ _ _ (zy q) _ hd c d
  constructor
  · rintro ⟨_,x,y⟩
    exact Prod.ext (xeq.mp x) (yeq.mp y)
  · intro e
    subst q
    exact ⟨hd,xeq.mpr rfl,yeq.mpr rfl⟩

theorem first_four_law (i : Zed) (p q : XY Zed) (h : K) (cert : steady i p)
    (lo : -inject windowSize ≤ h) (hi : h ≤ inject windowSize) : Live i h q ↔ q=p := by
  obtain ⟨a,b,c,d,e⟩ := cert
  exact both_law _ _ _ (interval_law _ _ a lo hi) (interval_law _ _ b lo hi)
    (interval_law _ _ c lo hi) (interval_law _ _ d lo hi) (interval_law _ _ e lo hi) _

theorem last_law (q : XY Zed) (d h : K) (ok : 0<budget d)
    (lo : -d≤h) (hi : h≤d) : Live 9942 h q ↔ q=readt := by
  have bound := small_law d ok
  have a : -inject windowSize ≤ h := by grind
  have b : h ≤ inject windowSize := by grind
  obtain ⟨a1,a2,a3,a4,_⟩ := ClockData.last_law
  exact both_law _ _ _ (interval_law _ _ a1 a b) (interval_law _ _ a2 a b)
    (interval_law _ _ a3 a b) (worst_law d h ok lo hi) (interval_law _ _ a4 a b) _

theorem adjacent_law (d : K) (hd : 0≤d) (bad : budget d ≤ 0) :
    Possible d 9942 adjacent := by
  obtain ⟨v,a,b,c,e⟩ := cut_law d hd bad
  have lo : -inject windowSize ≤ -v := by grind
  have hi : -v ≤ inject windowSize := by grind
  have nt : (inject windowSize:K)<inject (nominal 9942) := by
    have w := cast_positive (K:=K) (nominal 9942-windowSize) (by decide)
    unfold inject at *;rw [Ring.intCast_sub] at w;grind
  have mt : (inject (nominal 9942):K)<inject unitTime := by
    have w := cast_positive (K:=K) (unitTime-nominal 9942) (by decide)
    unfold inject at *;rw [Ring.intCast_sub] at w;grind
  refine ⟨-v,by grind,by grind,by grind,by grind,?_⟩
  obtain ⟨a1,a2,a3,_,a5⟩ := ClockData.last_law
  have f := interval_law _ _ a2 lo hi
  have g := interval_law _ _ a3 lo hi
  have j := interval_law _ _ a5 lo hi
  have eq := offset_law coordY 9942 (zy readt) (zy readt-1) (-v)
  rw [show (2*(zy readt-1+1-zy readt):Zed)=0 by decide] at eq
  change value critical (-v) + value (highGap coordY 9942 (zy readt-1)) (-v) = _ at eq
  rw [boundary_law] at eq
  have z : (inject 0:K) = 0 := by unfold inject;grind
  rw [z] at eq
  refine ⟨interval_law _ _ a1 lo hi,?_,?_⟩
  · change ReportsAt coordX 9942 (zx readt) (-v)
    exact ⟨by grind,by grind⟩
  · change ReportsAt coordY 9942 (zy readt-1) (-v)
    exact ⟨by grind,by grind⟩

theorem safe_law (d : K) (ok : 0 < budget d) : Safe d := by
  have small := small_law d ok
  have pinned (i : Zed) (u : XY Zed) (z : XY K) (cert : steady i u) (w : PointAt d i z) :
      inside (tenBox u) z := by
    obtain ⟨c,⟨h,l,r,_,_,e⟩,b⟩ := w
    have k := (first_four_law i u c h cert (by grind) (by grind)).mp e
    exact k ▸ b
  intro p q r s t hp hq hr hs ht
  obtain ⟨v,⟨h,l,m,_,_,e⟩,b⟩ := ht
  have eq := (last_law _ d h ok l m).mp e
  obtain ⟨a1,a2,a3,a4⟩ := four_law
  have boxes : Boxes p q r s t := ⟨pinned _ _ _ a1 hp, pinned _ _ _ a2 hq, pinned _ _ _ a3 hr,
    pinned _ _ _ a4 hs,eq ▸ b⟩
  exact ten_fit_law _ _ _ _ _ ((ten_boxes_law _ _ _ _ _).mpr boxes)

theorem zero_law (d : K) (hd : 0≤d) (i : Zed) (p : XY Zed)
    (a : 0 < nominal i) (b : nominal i < unitTime) (cert : steady i p) :
    Possible d i p := by
  have u := cast_positive (K:=K) _ a
  have v := cast_positive (K:=K) _ (Int.sub_pos_of_lt b)
  have w := cast_positive (K:=K) windowSize (by decide)
  have k : (inject (nominal i) : K) < inject unitTime := by
    unfold inject at *;rw [Ring.intCast_sub] at v;grind
  exact ⟨0,by grind,by grind,by grind,by grind,
    (first_four_law _ _ _ 0 cert (by grind) (by grind)).mpr rfl⟩

def mapped (p : XY Zed) : XY K := (inject (zx p),inject (zy p))

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem map_cut_law (p q r s t : XY Zed) :
    (inject (cut p q r s t):K) =
    deltaQ (lead (mapped p) (mapped q) (mapped r) (mapped s) (mapped t))
      (mix (mapped p) (mapped q) (mapped r) (mapped s) (mapped t))
      (tailQ (mapped p) (mapped q) (mapped r) (mapped s) (mapped t)) := by
  simp only [cut, deltaQ, mix, along, lead, tailQ, firstW, secondW, turn, dx, dy, dk,
    x, y, mapped, inject, zx, zy, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_add]

theorem shared_law (d : K) (i : Zed) (p q : XY Zed)
    (time : Possible d i p) (inside0 : insideI p q) : PointAt d i (mapped q) := by
  have atBand (c z : Int) (h : strictI (absI (z-stepI*c)) span) : inBand (tenBand c) (inject z : K) := by
    change ((z-stepI*c).natAbs:Int) < span at h
    have lb := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (z-(stepI*c-span)) (by omega)
    have ub := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (stepI*c+span-z) (by omega)
    rw [Ring.intCast_sub] at lb ub
    simp only [inBand,tenBand,iv,lo,hi,inject]
    constructor <;> grind
  exact ⟨p,time,atBand _ _ inside0.1,atBand _ _ inside0.2⟩

theorem failure_law (d : K) (hd : 0≤d) (bad : budget d≤0) :
    ¬Safe d ∧ cleanSet ∧ tiltedSet := by
  obtain ⟨c1,c2,c3,c4⟩ := four_law
  have p := zero_law d hd _ _ (by decide) (by decide) c1
  have q := zero_law d hd _ _ (by decide) (by decide) c2
  have r := zero_law d hd _ _ (by decide) (by decide) c3
  have s := zero_law d hd _ _ (by decide) (by decide) c4
  have t := adjacent_law d hd bad
  refine ⟨?_,hyperbola_law,ellipse_law⟩
  intro all
  obtain ⟨⟨i1,i2,i3,i4,i5⟩,_,cutNeg⟩ := ellipse_law
  have g := (all _ _ _ _ _ (shared_law _ _ _ _ p i1) (shared_law _ _ _ _ q i2)
    (shared_law _ _ _ _ r i3) (shared_law _ _ _ _ s i4) (shared_law _ _ _ _ t i5)).2.2.1
  rw [← map_cut_law] at g
  unfold strictI at cutNeg
  have lifted := cast_positive (K:=K) _ (Int.sub_pos_of_lt cutNeg)
  unfold inject at *
  rw [Ring.intCast_sub] at lifted
  grind

theorem exact_law (d : K) (hd : 0 ≤ d) : Safe d ↔ 0 < budget d := by
  constructor
  · intro ok
    by_cases u : 0 < budget d
    · exact u
    · exact False.elim ((failure_law _ hd (by grind)).1 ok)
  · exact safe_law _

theorem nonempty_law (d : K) (hd : 0 ≤ d) :
    PointAt d 58 (mapped (mid readp)) ∧ PointAt d 1724 (mapped (mid readq)) ∧
    PointAt d 5234 (mapped (mid readr)) ∧ PointAt d 8281 (mapped (mid reads)) ∧
    PointAt d 9942 (mapped (mid readt)) := by
  obtain ⟨c1,c2,c3,c4⟩ := four_law
  have b : 0 < budget (0:K) := by
    have p := cast_positive (K:=K) ClockData.offset (by decide)
    unfold budget;grind
  have h := (last_law readt 0 (0:K) b (by grind) (by grind)).mpr rfl
  have a := cast_positive (K:=K) (nominal 9942) (by decide)
  have z := cast_positive (K:=K) (unitTime - nominal 9942) (by decide)
  have last : Possible d 9942 readt := by
    unfold inject at z a
    rw [Ring.intCast_sub] at z
    refine ⟨0,by grind,by grind,?_,?_,h⟩ <;> unfold inject <;> grind
  have center (p : XY Zed) : insideI p (mid p) := by
    simp only [insideI, mid, intPair, zx, zy, Int.sub_self]
    unfold bothI strictI
    decide
  exact ⟨shared_law _ _ _ _ (zero_law d hd _ _ (by decide) (by decide) c1) (center _),
    shared_law _ _ _ _ (zero_law d hd _ _ (by decide) (by decide) c2) (center _),
    shared_law _ _ _ _ (zero_law d hd _ _ (by decide) (by decide) c3) (center _),
    shared_law _ _ _ _ (zero_law d hd _ _ (by decide) (by decide) c4) (center _),
    shared_law _ _ _ _ last (center _)⟩
end FirstSlip
