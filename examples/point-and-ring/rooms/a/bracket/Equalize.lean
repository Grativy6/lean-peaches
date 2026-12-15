import Deficits

/-! The reference deficits and angular bound 4 admit an exact
reduction to 29 probes on each circle with one power per circle. -/
noncomputable section
namespace RingLab.Probe.Band
open Finset
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {A : Array I} {B : Array J} {C : Array K}

omit [Fintype I] [Fintype J] in
theorem enlarge {d D : ℝ} (ok : Covers A B d) (more : d<D) : Covers A B D := by
  intro z
  obtain ⟨i,j,h⟩ := ok z
  exact ⟨i,j,h.trans more⟩

theorem fixed (ok : Covers A B tightGap) (other : Covers A C wideGap)
    (budget : cost A B C < 62435.3) :
    ∃ (s : Finset I) (u : Finset J) (v : Finset K),
      s.card=29 ∧ u.card=29 ∧ v.card=29 ∧
      0<spare A.a B.a tightGap s u ∧ 0<spare A.a C.a wideGap s v ∧
      62435.202 < cost A B C := by
  obtain ⟨s,u,a,f⟩ := balance ok
  obtain ⟨t,v,b,g⟩ := balance other
  obtain ⟨_,i,_,j⟩ := certified_gaps
  have a' : 0<spare A.a B.a ceilingB s u := by
    unfold spare at f ⊢
    linarith [mul_le_mul_of_nonneg_left i.le (Nat.cast_nonneg (α:=ℝ) s.card)]
  have b' : 0<spare A.a C.a ceilingC t v := by
    unfold spare at g ⊢
    linarith [mul_le_mul_of_nonneg_left j.le (Nat.cast_nonneg (α:=ℝ) t.card)]
  obtain ⟨eq,x,y,z⟩ := fixed_counts (enlarge ok i) (enlarge other j) a b
    (near_optimum a b a' b' budget)
  have bound := floor_total safe.2.1 a b a' b'
  rw [x,←eq] at bound
  rw [x] at bound
  exact ⟨s,u,v,x,y,z,f,by rwa [eq],at29.trans bound⟩

theorem lower (ok : Covers A B tightGap) (other : Covers A C wideGap) :
    62435.202 < cost A B C := by
  by_cases small : cost A B C < 62435.3
  · obtain ⟨_,_,_,_,_,_,_,_,h⟩ := fixed ok other small
    exact h
  linarith

def mean (A : Array I) (s : Finset I) := (∑ i ∈ s, A.a i)/29

theorem mean_bound (A : Array I) {s : Finset I} (size : s.card=29) :
    0<mean A s ∧ 29*charge (mean A s) ≤ bill A := by
  have pos : 0<mean A s := div_pos (sum_pos (fun i _ ↦ A.pos _)
    (card_pos.mp (by omega))) (by norm_num)
  let z := mean A s
  refine ⟨pos,?_⟩
  calc
    _ = ∑ i ∈ s, (charge z+8/z^3*(z-A.a i)) := by
      rw [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,sum_const,
          nsmul_eq_mul,nsmul_eq_mul,size]
      have h : 29*z=∑ i ∈ s, A.a i := by unfold z mean;ring
      push_cast
      rw [h,sub_self,mul_zero,add_zero]
    _ ≤ ∑ i ∈ s, charge (A.a i) := sum_le_sum fun i _ ↦ tangent (A.pos i) pos
    _ ≤ bill A := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ by unfold charge;positivity)

def Fits (a b c : ℝ) := 0<a ∧ 0<b ∧ 0<c ∧
  a+b+2/29 < tightGap ∧ a+c+2/29 < wideGap

def price (a b c : ℝ) := 29*(charge a+charge b+charge c)

theorem example_cost : Fits 0.063058901 0.065083438 0.140479873 ∧
    price 0.063058901 0.065083438 0.140479873 < 62435.205 := by
  obtain ⟨a,_,b,_⟩ := certified_gaps
  norm_num [Fits,price,charge]
  constructor <;> linarith

theorem compress (ok : Covers A B tightGap) (other : Covers A C wideGap) :
    ∃ a b c, Fits a b c ∧ price a b c ≤ cost A B C := by
  by_cases small : cost A B C < 62435.3
  · obtain ⟨s,u,v,x,y,z,f,g,_⟩ := fixed ok other small
    obtain ⟨pa,aa⟩ := mean_bound A x
    obtain ⟨pb,bb⟩ := mean_bound B y
    obtain ⟨pc,cc⟩ := mean_bound C z
    refine ⟨_,_,_,⟨pa,pb,pc,?_,?_⟩,?_⟩
    · unfold spare at f
      rw [x] at f
      push_cast at f
      unfold mean
      linarith only [f]
    · unfold spare at g
      rw [x] at g
      push_cast at g
      unfold mean
      linarith only [g]
    unfold price cost
    linarith only [aa,bb,cc]
  exact ⟨_,_,_,example_cost.1,le_trans example_cost.2.le (by linarith)⟩

def center (a : ℝ) (h : 0<a) : Array (Fin 29) := ⟨grid,fun _ ↦ a,fun _ ↦ h⟩
def guard (b : ℝ) (h : 0<b) : Array (Fin 29) := ⟨rim,fun _ ↦ b,fun _ ↦ h⟩

theorem implement {a b d : ℝ} (ha : 0<a) (hb : 0<b) (sep : a+b+2/29<d) :
    Covers (center a ha) (guard b hb) d := by
  intro z
  obtain ⟨i,j,span⟩ := stagger (N:=29) (by decide) z
  refine ⟨i,j,?_⟩
  change a+4*dist (grid i) z + (b+4*dist (rim j) z)<d
  push_cast at span
  linarith

theorem invoice {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    cost (center a ha) (guard b hb) (guard c hc) = price a b c := by
  simp [cost,price,bill,center,guard]
  ring

def Affordable (E : ℝ) :=
  ∃ (l m n : ℕ) (A : Array (Fin l)) (B : Array (Fin m)) (C : Array (Fin n)),
    Covers A B tightGap ∧ Covers A C wideGap ∧ cost A B C ≤ E

theorem exact_budget (E : ℝ) :
    Affordable E ↔ ∃ a b c, Fits a b c ∧ price a b c ≤ E := by
  constructor
  · rintro ⟨_,_,_,_,_,_,ok,other,cap⟩
    obtain ⟨a,b,c,h,low⟩ := compress ok other
    exact ⟨a,b,c,h,low.trans cap⟩
  rintro ⟨a,b,c,⟨ha,hb,hc,ab,ac⟩,cap⟩
  exact ⟨29,29,29,_,_,_,implement ha hb ab,implement ha hc ac,
    by rwa [invoice]⟩

#print axioms fixed
#print axioms lower
#print axioms example_cost
#print axioms compress
#print axioms implement
#print axioms exact_budget
end RingLab.Probe.Band
