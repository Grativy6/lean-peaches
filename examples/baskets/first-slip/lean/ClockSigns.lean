import ClockData
namespace ClockSigns
open Lean.Grind Std TenGuard TenReports ClockData
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def inject (i : Zed) : K := i

def value (p : Poly) (h : K) :=
  inject (pc p) + inject (pl p)*h + inject (ps p)*h*h

def original (p : Poly) (t : K) :=
  inject (pc p)*inject unitTime*inject unitTime + inject (pl p)*inject unitTime*t + inject (ps p)*t*t

def budget (d : K) :=
  inject offset - inject rate*d - inject bow*d*d

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem shift_law (p : Poly) (i : Zed) (h : K) :
    value (curve p i) h = original p (inject (nominal i) + h) := by
  simp only [value,original,curve,shiftBy,pc,pl,ps,poly,inject,Ring.intCast_add,Ring.intCast_mul]
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem combine_law (p q : Poly) (a b : Zed) (h : K) :
    value (combine p q a b) h = inject a * value p h + inject b * value q h := by
  simp only [combine,value,pc,pl,ps,poly,inject,Ring.intCast_mul,Ring.intCast_add]
  grind

theorem cast_positive (v : Zed) (h : 0<v) : (0:K)<inject v :=
  OrderedRing.pos_intCast_of_pos _ h

theorem positive_law (a b c m x : K) (hm : 0<m) (l : -m≤x) (r : x≤m)
    (first : 0<a-b*m+c*m*m) (middle : 0<a-c*m*m) (last : 0<a+b*m+c*m*m) :
    0<a+b*x+c*x*x := by
  have eq : (m+m)*(m+m)*(a+b*x+c*x*x) =
      (m-x)*(m-x)*(a-b*m+c*m*m) + (m+x)*(m+x)*(a+b*m+c*m*m) +
      ((m-x)*(m+x)+(m-x)*(m+x))*(a-c*m*m) := by grind
  have n : 0≤m-x := by grind
  have p : 0≤m+x := by grind
  have k := OrderedRing.mul_le_mul_of_nonneg_right n p
  have z := OrderedRing.mul_le_mul_of_nonneg_right (show 0≤(m-x)*(m+x)+(m-x)*(m+x) by grind)
    (show 0≤a-c*m*m by grind)
  have left := OrderedRing.mul_le_mul_of_nonneg_right
    (show 0≤(m-x)*(m-x) by have v:=OrderedRing.mul_le_mul_of_nonneg_right n n;grind)
    (show 0≤a-b*m+c*m*m by grind)
  have right := OrderedRing.mul_le_mul_of_nonneg_right
    (show 0≤(m+x)*(m+x) by have v:=OrderedRing.mul_le_mul_of_nonneg_right p p;grind)
    (show 0≤a+b*m+c*m*m by grind)
  have pull : 0<(m+m)*(m+m)*(a+b*x+c*x*x) := by
    rw [eq]
    by_cases g : 0<m-x
    · have nn := OrderedRing.mul_pos (OrderedRing.mul_pos g g) first
      grind
    · have hh : 0<m+x := by grind
      have pp := OrderedRing.mul_pos (OrderedRing.mul_pos hh hh) last
      grind
  have mm := OrderedRing.mul_pos (show 0<m+m by grind) (show 0<m+m by grind)
  by_cases h : 0<a+b*x+c*x*x
  · exact h
  have bad := OrderedRing.mul_le_mul_of_nonneg_left (show a+b*x+c*x*x≤0 by grind) (show 0≤(m+m)*(m+m) by grind)
  grind

theorem interval_law (p : Poly) (h : K) (cert : secure p)
    (lo : -(inject windowSize)≤h) (hi : h≤inject windowSize) : 0<value p h := by
  obtain ⟨l,m,r⟩ := cert
  have l0 := cast_positive (K:=K) _ l
  have m0 := cast_positive (K:=K) _ m
  have r0 := cast_positive (K:=K) _ r
  apply positive_law _ _ _ _ _ (cast_positive windowSize (by decide)) lo hi
  all_goals simp only [atI,inject,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul] at * <;> grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem boundary_law (d : K) : value critical (-d) = budget d := by
  obtain ⟨a,b,c,_⟩ := edge_law
  unfold eqI at a b c
  simp only [value,budget,a,b,c,inject,Ring.intCast_sub]
  grind

theorem decreasing_law (d e : K) (hd : -(inject windowSize) ≤ d) (he : d ≤ e) :
    budget e ≤ budget d := by
  have b : (0:K)<inject bow := cast_positive _ (by decide)
  have s := OrderedRing.mul_le_mul_of_nonneg_left (show -inject windowSize≤e by grind)
    (show (0:K)≤inject bow by grind)
  have g := OrderedRing.mul_le_mul_of_nonneg_left hd (show (0:K)≤inject bow by grind)
  have a : (0:K) < inject rate - (inject bow * inject windowSize + inject bow * inject windowSize) := by
    have hp := cast_positive (K:=K) (rate-(bow*windowSize+bow*windowSize)) (by decide)
    simp only [inject,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul] at *
    exact hp
  have u : 0 ≤ inject rate + inject bow*d + inject bow*e := by grind
  have heq : budget d - budget e = (e-d)*(inject rate + inject bow*d + inject bow*e) := by
    unfold budget;grind
  have v := OrderedRing.mul_le_mul_of_nonneg_right (show 0≤e-d by grind) u
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem at_law (p : Poly) (i : Zed) :
    value p (inject i : K) = inject (atI p i) := by
  simp only [value,atI,inject,Ring.intCast_add,Ring.intCast_mul]

theorem bracket_law :
    0 < budget (inject 18 : K) ∧ budget (inject windowSize : K) < 0 := by
  obtain ⟨a,b⟩ := edge_law.2.2.2.2
  have e18 : -(inject 18:K) = inject (-18) := by unfold inject;grind
  have e19 : -(inject windowSize:K) = inject (-19) := by unfold inject windowSize;grind
  rw [←boundary_law,←boundary_law,e18,e19,at_law,at_law]
  refine ⟨cast_positive _ a,?_⟩
  have p := cast_positive (K:=K) _ (Int.sub_pos_of_lt (show atI critical (-19)<0 from b))
  unfold inject at *
  rw [Ring.intCast_sub] at p
  grind

theorem small_law (d : K) (h : 0 < budget d) : d < inject windowSize := by
  have m := cast_positive (K:=K) windowSize (by decide)
  by_cases u : d < inject windowSize
  · exact u
  have v := decreasing_law (inject windowSize) d (by grind) (by grind)
  have z := (bracket_law (K:=K)).2
  grind

theorem worst_law (d h : K) (ok : 0 < budget d) (mh : -d≤h) (ph : h≤d) :
    0 < value critical h := by
  have md := small_law d ok
  have e := decreasing_law (-h) d (by grind) (by grind)
  rw [←boundary_law (-h)] at e
  rw [show - -h=h by grind] at e
  grind

theorem cut_law (d : K) (hd : 0≤d) (h : budget d ≤ 0) :
    ∃ v : K, 0≤v ∧ v≤d ∧ v≤inject windowSize ∧ budget v≤0 := by
  by_cases g : d ≤ inject windowSize
  · exact ⟨d,hd,by grind,g,h⟩
  have z := (bracket_law (K:=K)).2
  have w := cast_positive (K:=K) windowSize (by decide)
  exact ⟨inject windowSize,by grind,by grind,by grind,by grind⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem offset_law (p : Poly) (i x y : Zed) (h : K) :
    value (lowGap p i x) h + value (highGap p i y) h =
     inject (2*(y+1-x)) * value (curve coordD i) h := by
  unfold lowGap highGap
  rw [combine_law,combine_law]
  simp only [inject,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_sub]
  grind

def ReportsAt (p : Poly) (i z : Zed) (h : K) :=
  0≤value (lowGap p i z) h ∧ 0≤value (highGap p i z) h

theorem unique_law (p : Poly) (i x y : Zed) (h : K)
    (den : 0<value (curve coordD i) h)
    (lo : 0<value (lowGap p i x) h) (hi : 0<value (highGap p i x) h) :
    ReportsAt p i y h ↔ y=x := by
  constructor
  · rintro ⟨a,b⟩
    have force (u v : Int) (pos : 0 < value (lowGap p i u) h + value (highGap p i v) h) : u≤v := by
      by_cases g : u≤v
      · exact g
      have z : (inject (2*(v+1-u)) : K) ≤ 0 := by
        have t := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (0-2*(v+1-u)) (by omega)
        rw [Ring.intCast_sub] at t
        unfold inject;grind
      rw [offset_law] at pos
      have bad := OrderedRing.mul_le_mul_of_nonneg_right z (show 0≤value (curve coordD i) h by grind)
      grind
    have one := force x y (by grind)
    have two := force y x (by grind)
    exact Int.le_antisymm two one
  · intro a
    subst y
    exact ⟨by grind,by grind⟩
end ClockSigns
