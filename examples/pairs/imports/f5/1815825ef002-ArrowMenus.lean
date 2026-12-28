import ArrowAliases

namespace Detect
open Marked Twelve

-- Answers are loss bits. Slots 0,...,11 are failures. Slot 12 is healthy.
def fixed (n : ℕ) (qs : List ℕ) : Prop :=
  (∀ q ∈ qs, q ∈ Twelve.all) ∧
  ∀ i, i<n → ∀ j, j<n → i≠j → ∃ q ∈ qs, q.testBit i ≠ q.testBit j

def tests : List ℕ := [2375,2405,1424,2747,31]
theorem five : fixed 13 tests ∧ tests.length=5 := by
  have T : tests.all (fun q => Twelve.all.contains q) = true ∧
      (List.range 13).all (fun i => (List.range 13).all (fun j =>
        i==j || tests.any (fun q => q.testBit i != q.testBit j))) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,List.contains_iff_mem,List.any_eq_true,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at T
  exact ⟨⟨T.1,fun i hi j hj u => (T.2 i hi j hj).resolve_left u⟩,rfl⟩

theorem compulsory {qs : List ℕ} (h : fixed 12 qs) : ∃ q ∈ qs, q ∈ tet := by
  obtain ⟨q,hq,hx⟩ := h.2 6 (by decide) 10 (by decide) (by decide)
  have T : Twelve.all.filter (fun q => q.testBit 6 != q.testBit 10) = tet := by decide +kernel
  exact ⟨q,hq, T ▸ (show q ∈ Twelve.all.filter (fun q => q.testBit 6 != q.testBit 10)
    from List.mem_filter.mpr ⟨h.1 q hq,bne_iff_ne.mpr hx⟩)⟩

-- Every row is a menu of tests that separate one pair. A successful
-- checklist must meet the first row, in whichever order we ask it.
def meets (qs : List ℕ) (rows : List (List ℕ)) : Prop :=
  ∀ r ∈ rows, ∃ q ∈ qs, q ∈ r

def possible : ℕ → List (List ℕ) → Bool
  | 0, rows => rows.isEmpty
  | _+1, [] => true
  | k+1, r::rs => r.any fun q => possible k (rs.filter fun t => !t.contains q)

theorem sound {qs : List ℕ} {k : ℕ} {rows : List (List ℕ)}
    (s : meets qs rows) (b : qs.length ≤ k) : possible k rows=true := by
  induction k generalizing qs rows with
  | zero =>
    have z : qs=[] := List.length_eq_zero_iff.mp (by omega)
    cases rows with
    | nil => rfl
    | cons r rs =>
      obtain ⟨q,hq,_⟩ := s r (by simp)
      simp [z] at hq
  | succ k ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      obtain ⟨q,hq,member⟩ := s r (by simp)
      rw [possible,List.any_eq_true]
      refine ⟨q,member,ih (qs:=qs.erase q) ?_ ?_⟩
      · intro t ht
        obtain ⟨a,e⟩ := List.mem_filter.mp ht
        obtain ⟨p,hp,h⟩ := s t (List.mem_cons_of_mem _ a)
        have u : p≠q := by
          intro eq
          subst p
          simp [h] at e
        exact ⟨p,(List.mem_erase_of_ne u).mpr hp,h⟩
      · rw [List.length_erase_of_mem hq];omega

def core : List (ℕ × ℕ) :=
  [(6,10),(6,8),(8,10),(8,11),(6,9),(0,6),(2,6),(4,7),(6,11),(1,9),(3,9),
   (5,9),(0,2),(1,3),(1,4),(1,5),(1,7),(3,5),(3,7),(4,5),(5,7),(3,4)]
def menu (p : ℕ × ℕ) := Twelve.all.filter (fun q => q.testBit p.1 != q.testBit p.2)

theorem required {qs : List ℕ} (h : fixed 12 qs) : meets qs (core.map menu) := by
  have T : core.all (fun p => p.1 < 12 && p.2 < 12 && p.1 != p.2) = true := by decide +kernel
  intro r hr
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := List.mem_map.mp hr
  have u : (i < 12 ∧ j < 12) ∧ i≠j := by simpa using List.all_eq_true.mp T (i,j) hp
  obtain ⟨q,hq,e⟩ := h.2 _ u.1.1 _ u.1.2 u.2
  exact ⟨q,hq,List.mem_filter.mpr ⟨h.1 q hq,bne_iff_ne.mpr e⟩⟩

set_option maxHeartbeats 4500000 in
theorem exhausted : possible 4 (core.map menu)=false := by decide +kernel

theorem minimum {qs : List ℕ} (h : fixed 12 qs) : 5 ≤ qs.length := by
  by_contra e
  have u := sound (k:=4) (required h) (by omega)
  rw [exhausted] at u
  contradiction

end Detect
