import Compact

/- Exact answers for arbitrary per-label budgets. A budget c a caps
   the number of different terminal addresses visible under label a. -/
namespace Capacity
open Meter Blocks
variable {k n : Nat}

def demand (n : Nat) (c : Fin k → Nat) (a : Fin k) := n+1-c a

def feasible (n : Nat) (c : Fin k → Nat) :=
  Counts.total (demand n c) ≤ n ∧ ∀ a, 2*demand n c a ≤ n+1

theorem necessity (hk : 2≤k) {D : Device k n} {c} (h : fits D c) : feasible n c := by
  have pos : 0<k := by omega
  apply (Turns.criterion hk n (demand n c)).mp
  refine ⟨_,spaced (found D pos) hk,?_⟩
  intro a
  have u := need D pos h a
  unfold demand
  omega

theorem sufficiency (hk : 2≤k) {c : Fin k → Nat} (h : feasible n c) :
    ∃ D : Device k n, fits D c ∧ sized D (Compact.length k n) := by
  obtain ⟨s,w,g⟩ := (Turns.criterion hk n (demand n c)).mpr h
  refine ⟨Print.device (Compact.layout hk w),?_,Compact.fits_length hk w⟩
  apply (Print.budget _ _).mpr
  intro a
  change n+1 ≤ c a + Turns.uses s n a
  have u := g a
  unfold demand at u
  omega

theorem exact_profile (hk : 2≤k) (n : Nat) (c : Fin k → Nat) :
    (∃ D : Device k n, fits D c) ↔ feasible n c := by
  constructor
  · rintro ⟨_,p⟩
    exact necessity hk p
  · intro h
    obtain ⟨D,v,_⟩ := sufficiency hk h
    exact ⟨D,v⟩

/-- The finite-label count also used by the orchard's Chair study.
    List membership gives the bound directly for arbitrary intervals. -/
theorem span (f : Fin k → Nat) (inj : ∀ i j, f i=f j → i=j)
    {base high : Nat} (floor : ∀ a, base ≤ f a)
    (ceiling : ∀ a, f a ≤ high) (pos : 0<k) :
    base + k ≤ high+1 := by
  let g : Fin k → Fin (high+1-base) := fun a =>
    ⟨f a-base,by have := floor a;have := ceiling a;omega⟩
  have unique : ((List.finRange k).map g).Nodup := by
    rw [List.Nodup,List.pairwise_iff_getElem]
    intro i j l h lt
    simp only [List.length_map] at l h
    rw [List.getElem_map,List.getElem_map]
    intro e
    have one := congrArg Fin.val e
    have x := floor ((List.finRange k)[i])
    have y := floor ((List.finRange k)[j])
    simp only [g] at one
    have eq := congrArg Fin.val (inj (List.finRange k)[i] (List.finRange k)[j] (by omega))
    rw [List.getElem_finRange,List.getElem_finRange] at eq
    change i=j at eq
    omega
  have sub : (List.finRange k).map g ⊆ List.finRange (high+1-base) :=
    fun _ _ => List.mem_finRange _
  have le := unique.length_le_of_subset sub
  simp only [List.length_map,List.length_finRange] at le
  omega

theorem reaches (B : Layout k n) (pos : 0<k) {t} (lt : t≤n) :
    ∃ a, (t+1)*(k-1) ≤ B.site t a := by
  induction t with
  | zero =>
    obtain ⟨a,h⟩ := Counts.top pos (B.site 0)
    have u := span _ (B.unique 0 lt) (fun _ => Nat.zero_le _) h pos
    exact ⟨a,by simp only [Nat.zero_add,Nat.one_mul];omega⟩
  | succ t ih =>
    obtain ⟨a,l⟩ := ih (by omega)
    obtain ⟨b,h⟩ := Counts.top pos (B.site (t+1))
    have floor : ∀ x, (t+1)*(k-1) ≤ B.site (t+1) x :=
      fun x => Nat.le_trans l (ordered B (by omega) a x)
    have u := span _ (B.unique _ lt) floor h pos
    exact ⟨b,by rw [Nat.succ_mul (t+1)]; omega⟩

theorem smallest (pos : 0<k) {D : Device k n} {N} (h : sized D N) :
    Compact.length k n ≤ N := by
  obtain ⟨a,w⟩ := reaches (found D pos) pos (Nat.le_refl n)
  have mem := (contains (found D pos) a (Nat.le_refl n) _).mpr ⟨n,Nat.le_refl _,rfl⟩
  have u := h _ _ (forced D pos a mem)
  unfold Compact.length
  omega

/-- No conflict between shortest storage and the requested privacy
    caps. Every feasible vector can be served on a shortest track. -/
theorem joint (hk : 2≤k) (n N : Nat) (c : Fin k → Nat) :
    (∃ D : Device k n, fits D c ∧ sized D N) ↔
    Compact.length k n ≤ N ∧ feasible n c := by
  constructor
  · rintro ⟨_,p,h⟩
    exact ⟨smallest (by omega) h,necessity hk p⟩
  · rintro ⟨l,h⟩
    obtain ⟨D,p,g⟩ := sufficiency hk h
    exact ⟨D,p,fun a z e => Nat.lt_of_lt_of_le (g a z e) l⟩

end Capacity
