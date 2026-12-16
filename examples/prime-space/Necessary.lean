import Seven

/-! The later roster can be read directly from earlier questions at a flat price. -/
namespace PrimeWorkshop.Frontier

variable {p n k : ℕ} {D : Roster}

/-- Some earlier panel admits p as a common prime that can replace
every other common prime on the panel, over the entire row. -/
def identified (n k p : ℕ) :=
  p.Prime ∧ ∃ I, valid n k I ∧ value n I ≠ 1 ∧ p ∣ value n I ∧
    ∀ q : ℕ, q.Prime → q ∣ value n I → wider n q p

theorem recover_later (lo : 2 ≤ n) (plan : stable n k D) :
    p ∈ D ↔ identified n k p := by
  constructor
  · exact fun mem => ⟨essential plan.1 mem,pins plan mem⟩
  rintro ⟨_,I,ok,bad,_,pin⟩
  obtain ⟨q,mem,pr,d⟩ := plan.1.1 I ok bad
  have qp := pin q pr d
  exact read_prime (seen_label lo plan mem) qp (top_label plan mem qp) ▸ mem

theorem minimum_exists (lo : 2 ≤ n) (k : ℕ) : ∃ D, best n k D := by
  let D := Finset.range (n+1)
  have full : serves n k D := by
    intro I ok bad
    cases I with
    | nil => exact ⟨2,Finset.mem_range.mpr (by omega),Nat.prime_two,by simp [value]⟩
    | cons i rest =>
      obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd bad
      have le := bound pr (ok.2 i (by simp)).2.le ((common ..).mp d i (by simp))
      exact ⟨q,Finset.mem_range.mpr (by omega),pr,d⟩
  classical
  have ex : ∃ m : ℕ, ∃ E : Roster, serves n k E ∧ E.card = m := ⟨_,D,full,rfl⟩
  obtain ⟨E,good,size⟩ := Nat.find_spec ex
  exact ⟨E,good,fun F hit => size.le.trans (Nat.find_min' ex ⟨F,hit,rfl⟩)⟩

noncomputable def price (n k : ℕ) : ℕ :=
  if h : 2 ≤ n then ((minimum_exists h k).choose).card else 0

theorem optimum (lo : 2 ≤ n) (k : ℕ) : ∃ D : Roster, best n k D ∧ D.card = price n k := by
  exact ⟨_,(minimum_exists lo k).choose_spec,by simp [price,lo]⟩

theorem flat (lo : 2 ≤ n) (same : price n k = price n (k+1)) :
    (∃! B, best n (k+1) B) ∧
      ∀ B, best n (k+1) B → ∀ r, r ∈ B ↔ identified n k r := by
  obtain ⟨A,a,ea⟩ := optimum lo k
  obtain ⟨B,b,eb⟩ := optimum lo (k+1)
  have equal := ea.trans (same.trans eb.symm)
  have unique := flat_price lo a b equal
  refine ⟨unique,fun C c r => ?_⟩
  rw [unique.unique c b]
  exact recover_later lo (later_stable a b equal)

#print axioms flat

end PrimeWorkshop.Frontier
