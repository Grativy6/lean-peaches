import Growth

/-! A census without enumerating primes. For each tested prime multiply
all coefficients that exclude it. Take the gcd of these products.
This criterion works for every row and every list of genuine prime labels. -/
namespace PrimeWorkshop.Growth

def residual (n : ℕ) (P : List ℕ) :=
  FourColumns.joint 0 (P.map fun q => (away n q).prod)

theorem common (n p : ℕ) (I : List ℕ) :
    p ∣ panel n I ↔ ∀ i ∈ I, p ∣ entry n i := by
  simp [panel,FourColumns.divisor]

theorem across (n p : ℕ) (P : List ℕ) :
    p ∣ residual n P ↔ ∀ q ∈ P, p ∣ (away n q).prod := by
  simp [residual,FourColumns.divisor]

/-- Any unrecognized gcd divides the residual. -/
theorem bounds {n k : ℕ} {P I : List ℕ} (legalI : legal n k I)
    (avoid : ∀ q ∈ P, ¬ q ∣ panel n I) :
    panel n I ∣ residual n P := by
  apply (across ..).mpr
  intro q hq
  have fail := avoid q hq
  rw [common] at fail
  push Not at fail
  obtain ⟨i,hi,out⟩ := fail
  have mem : entry n i ∈ away n q := List.mem_filter.mpr
    ⟨inside n i (legalI.2 i hi),by simpa using mt Nat.dvd_of_mod_eq_zero out⟩
  exact ((common n (panel n I) I).mp (dvd_refl _) i hi).trans (List.dvd_prod mem)

theorem all_sizes {n : ℕ} {P : List ℕ} (pr : PrimeRoutes.valid P.toFinset)
    (stop : residual n P = 1) (k : ℕ) : serves n k P.toFinset := by
  intro I legalI bad
  by_contra! miss
  apply bad
  apply Nat.dvd_one.mp
  rw [←stop]
  apply bounds legalI
  intro q hq
  have mem := List.mem_toFinset.mpr hq
  exact miss q mem (pr _ mem)

private theorem factor {xs : List ℕ} {p : ℕ} (pr : p.Prime) (h : p ∣ xs.prod) :
    ∃ c ∈ xs, p ∣ c := by
  induction xs with
  | nil => exact (pr.not_dvd_one h).elim
  | cons c cs ih =>
    rw [List.prod_cons] at h
    rcases pr.dvd_mul.mp h with a|b
    · exact ⟨c,List.mem_cons_self,a⟩
    obtain ⟨d,mem,dv⟩ := ih b
    exact ⟨d,List.mem_cons_of_mem _ mem,dv⟩

/-- One column for each label is enough to witness failure.
This direction does not require the labels to be prime. -/
theorem obstruction {n p : ℕ} {P : List ℕ} (pr : p.Prime) (h : p ∣ residual n P) :
    ∃ I, legal n P.length I ∧ p ∣ panel n I ∧ ∀ q ∈ P, ¬ q ∣ panel n I := by
  have chooseCol (q) (hq : q ∈ P) : ∃ i, (0 < i ∧ i < n) ∧ p ∣ entry n i ∧ ¬q ∣ entry n i := by
    obtain ⟨c,mem,dv⟩ := factor pr ((across ..).mp h q hq)
    obtain ⟨inc,out⟩ := List.mem_filter.mp mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp inc
    have := List.mem_range.mp hj
    exact ⟨j+1,by omega,dv,fun e => by simp [Nat.mod_eq_zero_of_dvd e] at out⟩
  choose! f good both using chooseCol
  refine ⟨P.map f,⟨by simp,?_⟩,(common ..).mpr ?_,?_⟩
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact good q hq
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact (both q hq).1
  intro q hq dv
  exact (both q hq).2 ((common ..).mp dv _ (List.mem_map_of_mem hq))

theorem exact_all {n : ℕ} {P : List ℕ} (pr : PrimeRoutes.valid P.toFinset) :
    serves n P.length P.toFinset ↔ residual n P = 1 := by
  refine ⟨?_,fun h => all_sizes pr h P.length⟩
  intro ok
  by_contra fail
  obtain ⟨p,prime,dv⟩ := Nat.exists_prime_and_dvd fail
  obtain ⟨I,legalI,hit,absent⟩ := obstruction prime dv
  have ne : panel n I ≠ 1 := fun e => prime.not_dvd_one (e ▸ hit)
  obtain ⟨q,hq,_,d⟩ := ok I legalI ne
  exact absent q (List.mem_toFinset.mp hq) d

#print axioms bounds
#print axioms all_sizes
#print axioms obstruction
#print axioms exact_all

end PrimeWorkshop.Growth
