import Growth

/-! A short list of actual gcds supplies necessary conditions on every
roster, including ones with primes outside a proposed answer. -/
namespace PrimeWorkshop.Growth

abbrev Witness := List ℕ × List ℕ

def genuine (n k : ℕ) (r : Witness) :=
  legal n k r.1 ∧ panel n r.1 ≠ 1 ∧ PrimeRoutes.valid r.2.toFinset ∧
    panel n r.1 ∣ PrimeRoutes.code r.2.toFinset ^ 10

def meets (D : Finset ℕ) (R : List Witness) :=
  ∀ r ∈ R, ∃ p ∈ r.2, p ∈ D

theorem necessary {D : Finset ℕ} {R : List Witness} {n k : ℕ}
    (ok : serves n k D) (checked : ∀ r ∈ R, genuine n k r) : meets D R := by
  intro r h
  obtain ⟨leg,ne,valid,factors⟩ := checked r h
  obtain ⟨p,mem,prime,dvd⟩ := ok r.1 leg ne
  have code := (Nat.prime_iff.mp prime).dvd_of_dvd_pow (dvd.trans factors)
  exact ⟨p,List.mem_toFinset.mp ((PrimeRoutes.named valid prime).mp code),mem⟩

def absent (R : List Witness) (U : Finset ℕ) :=
  R.find? fun r => r.2.all fun p => decide (p ∉ U)

/-- Branch on an unmet requirement. Each child adds one genuinely new label. -/
def seek (R : List Witness) (accept : Finset ℕ → Bool) : ℕ → Finset ℕ → Bool
  | 0, U => (absent R U).isSome || accept U
  | k+1, U =>
    match absent R U with
    | none => accept U
    | some r => r.2.all fun p => seek R accept k (insert p U)

theorem fresh {R : List Witness} {D U : Finset ℕ} {r : Witness}
    (h : absent R U = some r) (cover : meets D R) :
    ∃ p ∈ r.2, p ∈ D ∧ p ∉ U := by
  unfold absent at h
  obtain ⟨p,hp,mem⟩ := cover r (List.mem_of_find?_eq_some h)
  have ok := List.find?_some h
  simp only [List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨p,hp,mem,ok _ hp⟩

theorem search {R : List Witness} {D U : Finset ℕ} {accept : Finset ℕ → Bool}
    {b : ℕ} (h : meets D R) (sub : U ⊆ D) (cap : D.card ≤ U.card+b)
    (test : seek R accept b U = true) : ∃ X ⊆ D, accept X = true := by
  induction b generalizing U with
  | zero =>
    cases a : absent R U with
    | none => exact ⟨U,sub,by simpa [seek,a] using test⟩
    | some r =>
      obtain ⟨p,_,mem,out⟩ := fresh a h
      have eq : U=D := Finset.eq_of_subset_of_card_le sub (by omega)
      exact (out (eq.symm ▸ mem)).elim
  | succ b ih =>
    cases a : absent R U with
    | none => exact ⟨U,sub,by simpa [seek,a] using test⟩
    | some r =>
      obtain ⟨p,hp,mem,out⟩ := fresh a h
      simp only [seek,a,List.all_eq_true] at test
      exact ih (Finset.insert_subset mem sub)
        (by rw [Finset.card_insert_of_notMem out];omega) (test p hp)

/-- To classify rosters up to the budget, it suffices to recognize
the complete answers at the leaves and check their size. -/
theorem classify {n k b : ℕ} {D : Finset ℕ}
    (R : List Witness) (accept : Finset ℕ → Bool)
    (verified : ∀ r ∈ R, genuine n k r) (pass : seek R accept b ∅ = true)
    (full : ∀ X, accept X = true → X.card=b)
    (ok : serves n k D) (cap : D.card ≤ b) : accept D = true := by
  obtain ⟨X,sub,yes⟩ := search (necessary ok verified) (Finset.empty_subset D)
    (by simpa using cap : D.card ≤ (∅ : Finset ℕ).card+b) pass
  have eq := Finset.eq_of_subset_of_card_le sub (cap.trans_eq (full X yes).symm)
  exact eq ▸ yes

#print axioms necessary
#print axioms classify

end PrimeWorkshop.Growth
