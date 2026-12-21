import PaceEngine

/- Executable decision on the current finite list of occupied
   positive-count readings and one bit, set on the first gap
   *after* the mark. Order and duplicate cells do not matter.
   The size of the list and the arithmetic are separate costs. -/
namespace PaceSwitch
open Lever Pattern
abbrev Table := List (ℕ × ℕ)

def fits (A : Face) (L : Table) := ∀ r f, (r,f)∈L ↔ 0<f ∧ 0<A r f

def peak : Table → ℕ
  | [] => 0
  | (r,f)::L => if f=1 then max r (peak L) else peak L

def reacts (j : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.2<j → p.2*(j+1) ≠ (p.2+1)*p.1)

def switch (past : Bool) (L : Table) : Bool :=
  past && L.all (reacts (peak L))

def full (j : ℕ) : Table :=
  (List.range (j+1)).flatMap (fun r => (List.range r).map (fun i => (r,i+1)))

variable {L : Table} {j : ℕ} {A : Face} {w : Rates}

theorem peak_bound (L : Table) (t : ℕ) :
    peak L≤t ↔ ∀ r, (r,1)∈L → r≤t := by
  induction L with
  | nil => simp [peak]
  | cons x L ih =>
    obtain ⟨a,b⟩ := x
    by_cases h : b=1
    · subst b
      simp only [peak,ite_true,max_le_iff,ih,List.mem_cons,Prod.mk.injEq,and_true]
      exact ⟨fun ⟨p,q⟩ r e => e.elim (fun g => g.symm ▸ p) (q r),
        fun p => ⟨p a (.inl rfl), fun r e => p r (.inr e)⟩⟩
    simp [peak,h,Ne.symm h,ih]

theorem top (z : fits A L) (g : tip A j) : peak L=j := by
  have upper : peak L≤j := (peak_bound _ _).mpr (fun r e => g.2 r ((z _ _).mp e).2)
  have lower := (peak_bound L _).mp le_rfl j ((z _ _).mpr ⟨by decide,g.1⟩)
  exact le_antisymm upper lower

theorem check (z : fits A L) (g : tip A j) (b : Bool) :
    switch b L=true ↔ b=true ∧ registers A j := by
  rw [switch,Bool.and_eq_true,top z g,List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro u r f hit pos l
    exact of_decide_eq_true (u (r,f) ((z _ _).mpr ⟨pos,hit⟩)) l
  rintro h ⟨r,f⟩ m
  obtain ⟨pos,hit⟩ := (z _ _).mp m
  exact decide_eq_true (h r f hit pos)

theorem listed (a : populated w j) : fits (see w j) (full j) := by
  intro r f
  rw [full,List.mem_flatMap]
  constructor
  · rintro ⟨r₀,m,t⟩
    obtain ⟨i,y,u⟩ := List.mem_map.mp t
    simp only [Prod.mk.injEq] at u
    rw [List.mem_range] at m y
    have g : 0<f := by omega
    exact ⟨g,(actual a g).mpr (by omega)⟩
  rintro ⟨g,y⟩
  obtain ⟨v,l⟩ := (actual a g).mp y
  exact ⟨r,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨f-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel g]⟩⟩

theorem every (A : Face) (j : ℕ) (b : ∀ r f, 0<f → 0<A r f → f≤r ∧ r≤j) :
    ∃ L, fits A L := by
  classical
  refine ⟨(full j).filter (fun p => decide (0<p.2 ∧ 0<A p.1 p.2)),?_⟩
  intro r f
  simp only [List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  obtain ⟨v,l⟩ := b r f e.1 e.2
  have g := e.1
  rw [full,List.mem_flatMap]
  exact ⟨r,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨f-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel g]⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sample : switch false (full 18)=false ∧ switch true (full 17)=false ∧
    switch true (full 18)=true := by decide

end PaceSwitch
