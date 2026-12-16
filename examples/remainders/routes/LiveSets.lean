import RouteChoice
import RouteBounds

/-! One fixed route per currently available report. An effect is the set
of report identities still available, including which original rows they
are. Counts alone do not have this update rule. -/
namespace PrimeWorkshop.LiveSets
open PrimeWorkshop.Routes

variable {ι σ : Type*} [DecidableEq σ]

def retain (needs : ι → Finset σ) (s : Finset ι) (gone : Finset σ) :=
  s.filter fun i => Disjoint (needs i) gone

variable (needs : ι → Finset σ)

theorem step (s : Finset ι) (u v : Finset σ) :
    retain needs s (u ∪ v) = retain needs (retain needs s u) v := by
  ext i
  simp [retain,and_assoc]

theorem forget {s : Finset ι} {u v : Finset σ}
    (same : retain needs s u = retain needs s v) (more : Finset σ) :
    retain needs s (u ∪ more) = retain needs s (v ∪ more) := by
  rw [step,step,same]

/-- Reaching a set at a smaller price covers every continuation of a later visit.
The bound adds only the cost of the appended list. -/
theorem cheaper {s : Finset ι} {u v : Finset σ} (same : retain needs s u = retain needs s v)
    (price : u.card ≤ v.card) (more : Finset σ) :
    ∃ w, w.card ≤ v.card + more.card ∧ retain needs s w = retain needs s (v ∪ more) := by
  exact ⟨u ∪ more,(Finset.card_union_le ..).trans (Nat.add_le_add_right price _),
    forget needs same more⟩

variable [DecidableEq ι]

/-- Starting with no losses, either stop or charge one more name. -/
def reach (s : Finset ι) (names : Finset σ) : ℕ → Finset (Finset ι)
  | 0 => {s}
  | n+1 =>
    let old := reach s names n
    old ∪ old.biUnion fun t => names.image fun a => retain needs t {a}

theorem exact_reach (s : Finset ι) (names : Finset σ) (k : ℕ) (t : Finset ι) :
    t ∈ reach needs s names k ↔
    ∃ u ⊆ names, u.card ≤ k ∧ retain needs s u = t := by
  induction k generalizing t with
  | zero =>
    constructor
    · intro mem
      have e : t = s := by simpa [reach] using mem
      exact ⟨∅,Finset.empty_subset _,le_rfl,by simp [retain,e]⟩
    rintro ⟨u,_,h,rfl⟩
    have nil : u = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [nil,retain,reach]
  | succ k ih =>
    rw [reach,Finset.mem_union]
    constructor
    · rintro (stop|go)
      · obtain ⟨u,sub,h,rfl⟩ := (ih _).mp stop
        exact ⟨u,sub,by omega,rfl⟩
      obtain ⟨z,mem,add⟩ := Finset.mem_biUnion.mp go
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp add
      obtain ⟨u,sub,h,rfl⟩ := (ih _).mp mem
      exact ⟨u ∪ {a}, Finset.union_subset sub (Finset.singleton_subset_iff.mpr ha),
        (Finset.card_union_le ..).trans (by simp;omega),step ..⟩
    rintro ⟨u,sub,h,rfl⟩
    by_cases small : u.card ≤ k
    · exact Or.inl ((ih _).mpr ⟨u,sub,small,rfl⟩)
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < u.card by omega)
    have low := Finset.card_erase_lt_of_mem ha
    have prev := (ih _).mpr ⟨u.erase a,(Finset.erase_subset ..).trans sub,by omega,rfl⟩
    refine Or.inr (Finset.mem_biUnion.mpr ⟨_,prev,Finset.mem_image.mpr ⟨a,sub ha,?_⟩⟩)
    rw [←step,Finset.union_comm,Finset.singleton_union,Finset.insert_erase ha]

end PrimeWorkshop.LiveSets
