import ReadPrime

/-! Recover the prime from the marked positions alone. -/
namespace PrimeWorkshop.Frontier

variable {p q n : ℕ}

def visible (n p : ℕ) := ∃ i, inside n i ∧ p ∣ n.choose i

theorem end_of_run (pp : p.Prime) (seen : visible n p) :
    ∃ h j, 0 < h ∧ h < j ∧ j ≤ n ∧
      (∀ i < j, (¬p ∣ n.choose i) ↔ i < h) ∧ ¬p ∣ n.choose j := by
  obtain ⟨i,hi,d⟩ := seen
  have lt := ((first_char pp n).2 i d).trans_lt hi.2
  have ex : ∃ j, first p n < j ∧ ¬p ∣ n.choose j :=
    ⟨n,lt,by simpa using pp.not_dvd_one⟩
  have ok := Nat.find_spec ex
  refine ⟨first p n,Nat.find ex,first_pos pp n,ok.1,
    Nat.find_min' ex ⟨lt,by simpa using pp.not_dvd_one⟩,?_,ok.2⟩
  intro j hj
  constructor
  · intro miss
    have ne : first p n ≠ j := fun eq => miss (eq ▸ (first_char pp n).1)
    exact lt_of_not_ge fun ge => (Nat.find_min ex hj) ⟨lt_of_le_of_ne ge ne,miss⟩
  exact fun below hit => below.not_ge ((first_char pp n).2 _ hit)

theorem read_prime (seen : visible n p) (pq : wider n p q) (qp : wider n q p) : p = q := by
  have pp := qp.1
  have pr := pq.1
  obtain ⟨h,j,pos,lt,le,early,back⟩ := end_of_run pp seen
  have same (i : ℕ) (hi : i ≤ n) : (¬p ∣ n.choose i) ↔ ¬q ∣ n.choose i := by
    by_cases z : i=0
    · simp [z,pp.not_dvd_one,pr.not_dvd_one]
    by_cases z' : i=n
    · simp [z',pp.not_dvd_one,pr.not_dvd_one]
    have legal : inside n i := ⟨by omega,by omega⟩
    exact not_congr ⟨pq.2 i legal,qp.2 i legal⟩
  obtain ⟨a,ha⟩ := prime_power_return pp lt pos early back
  obtain ⟨b,hb⟩ := prime_power_return pr (n:=n) lt pos
    (fun i h => (same _ (h.le.trans le)).symm.trans (early i h)) ((same _ le).mp back)
  exact (pp.pow_inj pr (ha.symm.trans hb)).1

end PrimeWorkshop.Frontier
