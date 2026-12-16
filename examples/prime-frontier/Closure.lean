import Reached

/-! A candidate roster fails as soon as it is contained in a reachable
set of excluded labels while some other label survives. -/
namespace PrimeWorkshop.Frontier.Mask

def proper (m data : ℕ) := data &&& ((1 <<< ((1 <<< m)-1))-1)
def below (m data : ℕ) : List ℕ → ℕ
  | [] => data
  | j::js => discard m j (below m data js)
def bad (m data : ℕ) := below m (proper m data) (List.range m)

variable {m data : ℕ} {s : Bag}

theorem interval (m : ℕ) : encode (Finset.range m) = 2^m-1 := by
  unfold encode
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    have := Nat.two_pow_pos m
    omega

theorem proper_iff (hs : s ⊆ Finset.range m) :
    holds (proper m data) s ↔ holds data s ∧ s ≠ Finset.range m := by
  rw [holds,proper,Nat.testBit_and,Bool.and_eq_true,oneShift,oneShift,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq,ne_eq,← equal,interval]
  have := bound hs
  apply and_congr_right
  intro _
  omega

theorem below_iff (js : List ℕ) (hj : ∀ j ∈ js, j < m) (hs : s ⊆ Finset.range m) :
    holds (below m data js) s ↔
    ∃ u ⊆ Finset.range m, holds data u ∧ s ⊆ u ∧ ∀ j ∈ u, j ∉ s → j ∈ js := by
  induction js generalizing s with
  | nil =>
    constructor
    · exact fun h => ⟨s,hs,h,Finset.Subset.refl _,fun _ mem no => (no mem).elim⟩
    rintro ⟨u,_,hu,sub,e⟩
    have : u ⊆ s := fun j h => by by_contra hn;exact List.not_mem_nil (e j h hn)
    rwa [below,Finset.Subset.antisymm sub this]
  | cons j js ih =>
    obtain ⟨lo,tail⟩ := List.forall_mem_cons.mp hj
    rw [below,discard_iff lo hs,ih tail hs,ih tail (Finset.insert_subset
      (Finset.mem_range.mpr lo) hs)]
    constructor
    · rintro (⟨u,le,h,sub,mem⟩|⟨_,u,le,h,sub,mem⟩)
      · exact ⟨u,le,h,sub,fun i hi miss => List.mem_cons_of_mem _ (mem i hi miss)⟩
      refine ⟨u,le,h,(Finset.subset_insert ..).trans sub,?_⟩
      intro i hi miss
      by_cases e : i = j
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons_of_mem _ (mem i hi (by simp [e,miss]))
    rintro ⟨u,le,h,sub,mem⟩
    by_cases extra : j ∈ u ∧ j ∉ s
    · refine .inr ⟨extra.2,u,le,h,Finset.insert_subset extra.1 sub,?_⟩
      intro i hi out
      rw [Finset.mem_insert,not_or] at out
      exact (List.mem_cons.mp (mem i hi out.2)).resolve_left out.1
    refine .inl ⟨u,le,h,sub,?_⟩
    intro i hi out
    exact (List.mem_cons.mp (mem i hi out)).resolve_left (by
      rintro rfl;exact extra ⟨hi,out⟩)

theorem bad_iff (hs : s ⊆ Finset.range m) :
    holds (bad m data) s ↔ ∃ u ⊆ Finset.range m, holds data u ∧ u ≠ Finset.range m ∧ s ⊆ u := by
  rw [bad,below_iff _ (fun _ h => List.mem_range.mp h) hs]
  constructor
  · rintro ⟨u,le,h,sub,_⟩
    exact ⟨u,le,((proper_iff le).mp h).1,((proper_iff le).mp h).2,sub⟩
  rintro ⟨u,le,h,ne,sub⟩
  exact ⟨u,le,(proper_iff le).mpr ⟨h,ne⟩,sub,fun _ hi _ =>
    List.mem_range.mpr (Finset.mem_range.mp (le hi))⟩

end PrimeWorkshop.Frontier.Mask
