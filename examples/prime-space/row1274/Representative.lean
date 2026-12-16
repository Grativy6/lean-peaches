import All1274

/-! A divisor carried by one representative is carried by the whole
column. Condition on a prime outside the proposed roster surviving. -/
namespace PrimeWorkshop.Second
open PrimeWorkshop.Growth

def walk (choices tests : List ℕ) : ℕ → ℕ → Bool
  | 0, g => (FourColumns.next tests g).isSome
  | k+1,g =>
    match FourColumns.next tests g with
    | none => false
    | some q => choices.all fun v => v % q == 0 || walk choices tests k (Nat.gcd g v)

def represented (R : List ℕ) (x : ℕ) := R.any fun v => x % v == 0

theorem carry (R tests : List ℕ) (k g : ℕ) (pass : walk R tests k g = true)
    (xs : List ℕ) (small : xs.length ≤ k) (eligible : ∀ x ∈ xs, represented R x = true) :
    ∃ q ∈ tests, q ∣ FourColumns.joint g xs := by
  induction k generalizing g xs with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    cases h : FourColumns.next tests g with
    | none => simp [walk,h] at pass
    | some p =>
      obtain ⟨mem,dvd⟩ := FourColumns.chosen h
      exact ⟨p,mem,dvd⟩
  | succ k ih =>
    cases h : FourColumns.next tests g with
    | none => simp [walk,h] at pass
    | some p =>
      obtain ⟨mem,dvd⟩ := FourColumns.chosen h
      by_cases covers : ∀ x ∈ xs, p ∣ x
      · exact ⟨p,mem,(FourColumns.divisor ..).mpr ⟨dvd,covers⟩⟩
      push Not at covers
      obtain ⟨x,hx,miss⟩ := covers
      obtain ⟨v,mv,eq⟩ := List.any_eq_true.mp (eligible x hx)
      have vx := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp eq)
      obtain ⟨ys,sub,len,reorder⟩ := FourColumns.consume hx g
      simp only [walk,h,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at pass
      have step := (pass v mv).resolve_left (fun e => miss ((Nat.dvd_of_mod_eq_zero e).trans vx))
      obtain ⟨q,mq,dq⟩ := ih _ step ys (by omega) (fun j hj => eligible j (sub hj))
      obtain ⟨d,all⟩ := (FourColumns.divisor ..).mp dq
      obtain ⟨dg,dv⟩ := Nat.dvd_gcd_iff.mp d
      refine ⟨q,mq,?_⟩
      rw [reorder]
      exact (FourColumns.divisor ..).mpr ⟨Nat.dvd_gcd dg (dv.trans vx),all⟩

structure Case where
  name : ℕ
  tests : List ℕ
  factors : List ℕ

def accept (D : Finset ℕ) (k : ℕ) (a : Case) :=
  a.tests.all (fun q => decide (q ∈ D)) &&
  (columns 1274).all (fun c => c % a.name != 0 || represented a.factors c) &&
  walk a.factors a.tests k 0

theorem from_cases (D : Finset ℕ) (k : ℕ) (cases : List Case)
    (primeD : PrimeRoutes.valid D)
    (complete : ∀ p ∈ full, p ∉ D → ∃ a ∈ cases, a.name=p)
    (pass : cases.all (accept D k) = true) : serves 1274 k D := by
  intro I h bad
  obtain ⟨p,hp,pr,dv⟩ := entire k I h bad
  by_cases insideD : p ∈ D
  · exact ⟨p,insideD,pr,dv⟩
  obtain ⟨a,ha,eq⟩ := complete p hp insideD
  have checked := List.all_eq_true.mp pass a ha
  simp only [accept,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨sub,valid⟩,exec⟩ := checked
  have representedI : ∀ x ∈ I.map (entry 1274), represented a.factors x = true := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have e := Nat.mod_eq_zero_of_dvd ((common ..).mp dv i hi)
    simpa [eq,e] using valid _ (inside _ _ (h.2 i hi))
  obtain ⟨q,hq,d⟩ := carry _ _ _ _ exec _ (by simpa using h.1) representedI
  exact ⟨q,sub _ hq,primeD _ (sub _ hq),d⟩

#print axioms carry
#print axioms from_cases

end PrimeWorkshop.Second
