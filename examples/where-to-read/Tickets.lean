import Greedy

/-! Retain a tag computed from the selected address. The final reader
gets the tag and the numerical reading, without the column number. -/
namespace PrimeWorkshop.Column
open Handle

def validPlan (N : ℕ) (f : ℕ → ℕ) (L : Finset ℕ) (dec : ℕ → ℕ → ℕ) :=
  ∀ x : Case, ask x ≤ N → clear x → f (ask x) ∈ L ∧ good dec x (f (ask x))

def tagged (N b c : ℕ) :=
  ∃ (send tag : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) (L : Finset ℕ),
    L.card ≤ b ∧ (L.image tag).card ≤ c ∧
    validPlan N send L (fun i => decode (tag i))

theorem shows {N b c : ℕ} (h : tagged N b c) : visible N b := by
  obtain ⟨f,t,d,L,le,_,ok⟩ := h
  exact ⟨f,fun i => d (t i),L,le,ok⟩

theorem tag_needed {N b c : ℕ} (pos : 0 < N) (h : tagged N b c) :
    Nat.primeCounting N + 1 ≤ b+c := by
  obtain ⟨f,t,d,L,le,cap,ok⟩ := h
  let slot (s : ℕ) : ℕ ⊕ ℕ := if f s < next s then .inl (f s) else .inr (t (f s))
  have valid (s : ℕ) (mem : s ∈ starts N) :
      f s ∈ L ∧ s ≤ f s ∧ (next s ≤ f s → d (t (f s)) 1 = next s) := by
    obtain ⟨low,high⟩ := member pos mem
    have all : handles s (f s) (fun i => d (t i)) := by
      intro x e clearX
      rw [←e]
      exact (ok x (e.le.trans high) clearX).2
    have registered := (ok _ ((tight_ask low).le.trans high) (tight_clear low)).1
    rw [tight_ask] at registered
    exact ⟨registered,(required low all).1,fun bad =>
      pure_miss (dec:=fun i => d (t i)) (i:=f s) low (after s).1 (after s).2 all (.inr bad)⟩
  have unique (s j : ℕ) (a : s ∈ starts N) (b : j ∈ starts N) (lt : s < j) :
      slot s ≠ slot j := by
    have whereJ := (valid j b).2.1
    have whereS := (member pos a).1
    have pr := (Nat.mem_primesLE.mp
      ((Finset.mem_insert.mp b).resolve_left (by omega))).2
    have edge := soon lt pr
    have strict := (after j).1
    unfold slot
    split_ifs with cs cj ck
    · exact fun eq => (by have e := Sum.inl.inj eq;omega)
    · simp
    · simp
    intro eq
    have matchTags := Sum.inr.inj eq
    have x := (valid s a).2.2 (not_lt.mp cs)
    have y := (valid j b).2.2 (not_lt.mp ck)
    rw [matchTags,y] at x
    omega
  have bound : (starts N).card ≤ (L.disjSum (L.image t)).card := by
    apply Finset.card_le_card_of_injOn slot
    · intro s mem
      have contained := (valid s mem).1
      unfold slot
      split
      · exact Finset.inl_mem_disjSum.mpr contained
      exact Finset.inr_mem_disjSum.mpr (Finset.mem_image_of_mem _ contained)
    intro i a j b e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (unique i j a b lt e).elim
    · exact eq
    exact (unique j i b a gt e.symm).elim
  rw [count,Finset.card_disjSum] at bound
  omega

#print axioms tag_needed
end PrimeWorkshop.Column
