import Representative

/-! The other row uses the same tried-and-checked divisor search.
Only its column list, possible surviving primes and certificates change. -/
namespace PrimeWorkshop.Pairing
open PrimeWorkshop.Growth PrimeWorkshop.Second

def catalog : List ℕ := [2,3,5,7,11,13,17,31,67,71,151,173,241,401,601,1201]
def completeList := catalog.toFinset

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem all (k : ℕ) : serves 1211 k completeList :=
  all_sizes (P:=catalog) (by unfold PrimeRoutes.valid;decide +kernel) (by decide +kernel) k

def acceptHere (D : Finset ℕ) (k : ℕ) (a : Case) :=
  a.tests.all (fun q => decide (q ∈ D)) &&
  (columns 1211).all (fun c => c % a.name != 0 || represented a.factors c) &&
  walk a.factors a.tests k 0

theorem enough (D : Finset ℕ) (k : ℕ) (cases : List Case)
    (primeD : PrimeRoutes.valid D)
    (complete : ∀ p ∈ completeList, p ∉ D → ∃ a ∈ cases, a.name=p)
    (pass : cases.all (acceptHere D k) = true) : serves 1211 k D := by
  intro I h bad
  obtain ⟨p,hp,pr,dv⟩ := all k I h bad
  by_cases insideD : p ∈ D
  · exact ⟨p,insideD,pr,dv⟩
  obtain ⟨a,ha,eq⟩ := complete p hp insideD
  have checked := List.all_eq_true.mp pass a ha
  simp only [acceptHere,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨sub,valid⟩,exec⟩ := checked
  have representedI : ∀ x ∈ I.map (entry 1211), represented a.factors x = true := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have e := Nat.mod_eq_zero_of_dvd ((common ..).mp dv i hi)
    simpa [eq,e] using valid _ (inside _ _ (h.2 i hi))
  obtain ⟨q,hq,d⟩ := carry _ _ _ _ exec _ (by simpa using h.1) representedI
  exact ⟨q,sub _ hq,primeD _ (sub _ hq),d⟩

#print axioms all
#print axioms enough
end PrimeWorkshop.Pairing
