import Catalogue

namespace Mixed
open ExactCut MissingReply

/-- For each m the grade counts multisets, with answers transported
along the same permutation as the questions. -/
theorem grade {m e f : ℕ} (hm : 5 ≤ m) (lo : 2 ≤ gap e f) (hi : gap e f ≤ 3)
    (xs : List ℕ) :
    (xs : Multiset ℕ) ∈ catalogue m (gap e f) ↔
    solves m (m+1) xs e f ∧ xs.length = 4*gap e f := by
  rw [in_catalogue lo,decomposition hm hi]

theorem blank {m : ℕ} (hm : 5 ≤ m) :
    (catalogue m 2).card = 4*m-2 ∧
    ∀ xs : List ℕ, (xs : Multiset ℕ) ∈ catalogue m 2 ↔
      solves m (m+1) xs 1 0 ∧ xs.length = 8 := by
  refine ⟨?_,fun xs => grade (e:=1) (f:=0) hm (by decide) (by decide) xs⟩
  rw [count (by omega : 3 ≤ m),show (triples 2).card = 6 by decide +kernel,
    show (triples (2-2)).card = 1 by decide +kernel]
  omega

theorem wrong {m : ℕ} (hm : 5 ≤ m) :
    (catalogue m 3).card = 12*m-14 ∧
    ∀ xs : List ℕ, (xs : Multiset ℕ) ∈ catalogue m 3 ↔
      solves m (m+1) xs 0 1 ∧ xs.length = 12 := by
  refine ⟨?_,fun xs => grade (e:=0) (f:=1) hm (by decide) (by decide) xs⟩
  rw [count (by omega : 3 ≤ m),show (triples 3).card = 10 by decide +kernel,
    show (triples (3-2)).card = 3 by decide +kernel]
  omega

theorem six_visits :
    (catalogue 16 2).card = 62 ∧ (catalogue 16 3).card = 178 ∧
    (∀ xs : List ℕ, (xs : Multiset ℕ) ∈ catalogue 16 2 ↔
      solves 16 17 xs 1 0 ∧ xs.length = 8) ∧
    (∀ xs : List ℕ, (xs : Multiset ℕ) ∈ catalogue 16 3 ↔
      solves 16 17 xs 0 1 ∧ xs.length = 12) := by
  have a := blank (m:=16) (by decide)
  have b := wrong (m:=16) (by decide)
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem ten_clean :
    ((triples 3).image (normal 16)).card = 10 := by
  rw [Finset.card_image_of_injective _ (distinct_clean (by decide : 3 ≤ 16))]
  decide +kernel

theorem at_two : solves 16 17 [1,16,49,64,1,64,16,16,49,49,32,2] 0 1 ∧
    ¬ ∃ i j k, [1,16,49,64,1,64,16,16,49,49,32,2].Perm (clean 16 i j k) := by
  have mem : built 16 3 [1,16,49,64,1,64,16,16,49,49,32,2] :=
    Or.inr ⟨1,0,0,2,Or.inl (by unfold low; decide),rfl,List.Perm.refl _⟩
  refine ⟨((twelve _).mpr mem).1,?_⟩
  rintro ⟨i,j,k,t⟩
  have h : 2 ∈ clean 16 i j k := t.mem_iff.mp (by decide)
  exact off_grid (by decide : 3 ≤ 16) (x:=2) (Or.inl (by unfold low;decide)) (in_clean h)
end Mixed
