import Group

/- A profile is minimal if no coordinate can be tightened without
   raising another. Every working device contains such a profile. -/
namespace Frontier
open Meter Capacity Blocks Counts
variable {k n : Nat}

def minimal (n : Nat) (c : Fin k → Nat) :=
  feasible n c ∧ ∀ d, feasible n d → (∀ i, d i ≤ c i) → d=c

def profile (s : Nat → Fin k) (n : Nat) (a : Fin k) := n+1-Turns.uses s n a

theorem inverse (s : Nat → Fin k) (n) :
    demand n (profile s n)=Turns.uses s n := by
  funext x
  have b := part (Turns.uses s n) x
  rw [Turns.sum] at b
  unfold demand profile
  omega

theorem used (n : Nat) {c : Fin k → Nat} (h : feasible n c)
    (limit : ∀ i, c i ≤ n+1) (exactCost : total (demand n c) = n) : minimal n c := by
  refine ⟨h,?_⟩
  intro d e p
  have mono : ∀ x, demand n c x ≤ demand n d x := by
    intro x
    exact Nat.sub_le_sub_left (p x) _
  have eq := Counts.same mono (Nat.le_antisymm (Counts.le mono)
    (Nat.le_trans e.1 (Nat.le_of_eq exactCost.symm)))
  funext i
  have v := congrFun eq i
  unfold demand at v
  have := p i
  have := limit i
  omega

theorem realized {s : Nat → Fin k} (ok : Turns.legal s n) : minimal n (profile s n) := by
  have h := inverse s n
  apply used
  · rw [feasible,h,Turns.sum]
    exact ⟨Nat.le_refl _,Turns.spaced ok⟩
  · exact fun i => Nat.sub_le _ _
  rw [h,Turns.sum]

theorem tighten (hk : 2≤k) {c : Fin k → Nat} (h : feasible n c) :
    ∃ s : Nat → Fin k, Turns.legal s n ∧ ∀ a, profile s n a ≤ c a := by
  obtain ⟨s,p,g⟩ := (Turns.criterion hk n _).mpr h
  refine ⟨s,p,?_⟩
  intro a
  have v := g a
  unfold demand at v
  unfold profile
  omega

theorem minimal_iff (hk : 2≤k) (n : Nat) (c : Fin k → Nat) :
    minimal n c ↔ feasible n c ∧ (∀ i, c i ≤ n+1) ∧ total (demand n c) = n := by
  constructor
  · rintro ⟨v,b⟩
    obtain ⟨s,w,g⟩ := tighten hk v
    have e := b _ (realized w).1 g
    refine ⟨v,?_⟩
    rw [← e,inverse,Turns.sum]
    exact ⟨fun i => Nat.sub_le _ _,rfl⟩
  · rintro ⟨h,l,e⟩
    exact used n h l e

theorem total_size (hk : 2≤k) {c : Fin k → Nat} (h : minimal n c) :
    total c = Compact.length k n := by
  obtain ⟨_,limit,v⟩ := (minimal_iff hk n c).mp h
  have e : (fun i => demand n c i + c i) = fun _ => n+1 := by
    funext i
    exact Nat.sub_add_cancel (limit i)
  have w := congrArg total e
  rw [plus,v,constant] at w
  have l := Nat.mul_le_mul_right (n+1) (show 1≤k by omega)
  rw [Nat.one_mul] at l
  rw [Compact.length,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm (n+1) k]
  omega

/-- More than a count comparison. The restricted writer uses, for each
    label, a subset of physical addresses already observable on D. -/
theorem subset (hk : 2≤k) (D : Device k n) :
    ∃ E : Device k n, (∀ a z, final E a z → final D a z) ∧
      ∃ c, minimal n c ∧ fits E c := by
  let B := found D (show 0<k by omega)
  refine ⟨Print.device B,fun a z h => forced D _ a (Print.visible B h),
    profile B.edge n,realized (spaced B hk),?_⟩
  rw [Print.budget]
  intro a
  unfold profile
  omega

end Frontier
