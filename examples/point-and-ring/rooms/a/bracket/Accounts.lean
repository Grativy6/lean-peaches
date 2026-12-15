import Weights

/-! Spend lower bounds with all terms retained. Small excess forces
each selected probe into a narrow interval and limits overlap. -/
noncomputable section
namespace RingLab.Probe.Band
open Finset
open scoped Classical

variable {I J K : Type}

def add (a : I → ℝ) (s : Finset I) (k b : ℝ) (i : I) :=
  if i ∈ s then k*a i-b else 0

def residual (A : Array I) (s t : Finset I) (r : Rate) (i : I) :=
  charge (A.a i) + add A.a s r.b.l r.b.k i + add A.a t r.c.l r.more i
def edge (B : Array J) (u : Finset J) (w : Weight) (j : J) :=
  charge (B.a j) + add B.a u w.l w.k j

theorem middle_nonneg {s t : Finset I} {r : Rate} (good : Good r) (A : Array I) (i : I) :
    0 ≤ residual A s t r i := by
  have a := A.pos i
  unfold residual add
  split_ifs
  · have := plane a good.2.2.2.1.1
    unfold Rate.shared at this
    dsimp only at this
    unfold Rate.more
    linarith
  · linarith [plane a good.1.1]
  · linarith [plane a good.2.1,good.2.2.2.2.1,show 0<room by norm_num [room]]
  simp [charge];positivity

theorem edge_nonneg {u : Finset J} {w : Weight} (val : Valid w) (B : Array J) (j : J) :
    0 ≤ edge B u w j := by
  unfold edge add
  split
  · linarith [plane (B.pos j) val]
  simp [charge];positivity

theorem unused {x : ℝ} (pos : 0<x) (low : charge x < room) : 1<x := by
  by_contra! le
  have := tangent pos one_pos
  norm_num [charge,room] at this low
  linarith

theorem middle_close {s t : Finset I} {r : Rate} (good : Good r) (A : Array I) (i : I)
    (tiny : residual A s t r i<room) :
    (i ∈ t → i ∈ s) ∧ (i ∈ s → cutLow<A.a i ∧ A.a i<cutHigh) ∧
      (i ∉ s → 1<A.a i) := by
  have pos := A.pos i
  unfold residual add at tiny
  split_ifs at tiny with h k l
  · have claim := limits good.2.2.2.1 pos
    unfold Rate.shared at claim
    dsimp only at claim
    unfold Rate.more at tiny
    exact ⟨fun _ ↦ h,fun _ ↦ claim (by linarith),fun no ↦ False.elim (no h)⟩
  · exact ⟨fun _ ↦ h,fun _ ↦ limits good.1 pos (by linarith),fun no ↦ False.elim (no h)⟩
  · exfalso
    linarith [plane pos good.2.1,good.2.2.2.2.1]
  exact ⟨fun no ↦ False.elim (l no),fun no ↦ False.elim (h no),fun _ ↦ unused pos (by simpa using tiny)⟩

theorem edge_close {u : Finset J} {w : Weight} (B : Array J) (j : J)
    (tiny : edge B u w j<room) :
    (j ∈ u → charge (B.a j)+w.l*B.a j-w.k < room) ∧ (j ∉ u → 1<B.a j) := by
  unfold edge add at tiny
  constructor
  · intro hit;rw [if_pos hit] at tiny;linarith
  intro miss
  rw [if_neg miss,add_zero] at tiny
  exact unused (B.pos j) tiny

variable [Fintype I] [Fintype J] [Fintype K]

theorem sum_add (a : I → ℝ) (s : Finset I) (l k : ℝ) :
    ∑ i, add a s l k i = l*(∑ i ∈ s,a i)-s.card*k := by
  unfold add
  rw [sum_ite_mem,univ_inter,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]

variable {A : Array I} {B : Array J} {C : Array K}
  {s t : Finset I} {u : Finset J} {v : Finset K}

theorem accounting (r : Rate) (a : s.card=u.card) (b : t.card=v.card) :
    cost A B C =
      r.base s.card t.card +
      (∑ i, residual A s t r i) + (∑ j, edge B u r.b j) + (∑ k, edge C v r.c k) +
      r.b.l * spare A.a B.a ceilingB s u + r.c.l * spare A.a C.a ceilingC t v := by
  unfold cost bill residual edge
  simp only [sum_add_distrib,sum_add,←a,←b]
  unfold Rate.base Rate.marginalB Rate.marginalC spare
  ring

structure Close (A : Array I) (B : Array J) (C : Array K)
    (s t : Finset I) (u : Finset J) (v : Finset K) : Prop where
  sub : t ⊆ s
  mid : ∀ i ∈ s, cutLow<A.a i ∧ A.a i<cutHigh
  tight : ∀ j ∈ u, cutLow<B.a j ∧ B.a j<cutHigh
  loose : ∀ k ∈ v, sideLow<C.a k
  outsideA : ∀ i ∉ s, 1<A.a i
  outsideB : ∀ j ∉ u, 1<B.a j
  outsideC : ∀ k ∉ v, 1<C.a k
  excess : spare A.a B.a ceilingB s u < 0.001
  counts : (s.card=29 ∨ s.card=30) ∧ (t.card=28 ∨ t.card=29)

theorem floor_total {r : Rate} (valid : Good r) (a : s.card=u.card) (b : t.card=v.card)
    (f : 0<spare A.a B.a ceilingB s u) (g : 0<spare A.a C.a ceilingC t v) :
    r.base s.card t.card < cost A B C := by
  rw [accounting r a b]
  have aa : 0≤ ∑ i, residual A s t r i := sum_nonneg (fun i _ ↦ middle_nonneg valid A i)
  have bb : 0≤ ∑ j, edge B u r.b j := sum_nonneg (fun j _ ↦ edge_nonneg valid.1.1 B j)
  have cc : 0≤ ∑ k, edge C v r.c k := sum_nonneg (fun k _ ↦ edge_nonneg valid.2.1 C k)
  linarith [mul_pos valid.1.1.1 f,mul_pos valid.2.1.1 g]

theorem near_optimum (a : s.card=u.card) (b : t.card=v.card)
    (f : 0<spare A.a B.a ceilingB s u) (g : 0<spare A.a C.a ceilingC t v)
    (budget : cost A B C < 62435.3) : Close A B C s t u v := by
  obtain ⟨r,valid,lower,counts⟩ := selection s.card t.card
  have count := counts ((floor_total valid a b f g).trans budget)
  have aa : ∀ i ∈ univ, 0≤residual A s t r i := fun i _ ↦ middle_nonneg valid A i
  have bb : ∀ j ∈ univ, 0≤edge B u r.b j := fun j _ ↦ edge_nonneg valid.1.1 B j
  have cc : ∀ k ∈ univ, 0≤edge C v r.c k := fun k _ ↦ edge_nonneg valid.2.1 C k
  rw [accounting r a b] at budget
  have e0 := sum_nonneg aa
  have e1 := sum_nonneg bb
  have e2 := sum_nonneg cc
  have e3 := mul_pos valid.1.1.1 f
  have e4 := mul_pos valid.2.1.1 g
  have limitA (i) := middle_close (s:=s) (t:=t) valid A i
    (by unfold room; linarith only [lower,budget,e1,e2,e3,e4,single_le_sum aa (mem_univ i)])
  have limitB (j) := edge_close (u:=u) (w:=r.b) B j
    (by unfold room; linarith only [lower,budget,e0,e2,e3,e4,single_le_sum bb (mem_univ j)])
  have limitC (k) := edge_close (u:=v) (w:=r.c) C k
    (by unfold room; linarith only [lower,budget,e0,e1,e3,e4,single_le_sum cc (mem_univ k)])
  exact ⟨fun i ↦ (limitA i).1,fun i ↦ (limitA i).2.1,
    fun j hj ↦ limits valid.1 (B.pos j) ((limitB j).1 hj),
    fun k hk ↦ floor_bound valid.2.2.1 (C.pos k) ((limitC k).1 hk),
    fun i ↦ (limitA i).2.2,fun j ↦ (limitB j).2,fun k ↦ (limitC k).2,
    by linarith only [budget,lower,e0,e1,e2,e4,
      mul_lt_mul_of_pos_right valid.2.2.2.2.2 f],count⟩

#print axioms accounting
#print axioms floor_total
#print axioms near_optimum
end RingLab.Probe.Band
