import FourColumns

/-! A row parameter for the published FourColumns argument.
The reference question is Horizon.serves, with 820 in place of 210.
FourColumns.consume and FourColumns.chosen are used unmodified. -/
namespace PrimeWorkshop.Growth

def entry (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => entry n i * (n-i) / (i+1)

def panel (n : ℕ) (I : List ℕ) := FourColumns.joint 0 (I.map (entry n))
def legal (n k : ℕ) (I : List ℕ) := I.length ≤ k ∧ ∀ i ∈ I, 0 < i ∧ i < n
def serves (n k : ℕ) (D : Finset ℕ) :=
  ∀ I, legal n k I → panel n I ≠ 1 → ∃ p ∈ D, p.Prime ∧ p ∣ panel n I

theorem correct (n i : ℕ) : entry n i = Nat.choose n i := by
  induction i with
  | zero => simp [entry]
  | succ i ih =>
    rw [entry,ih,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos i)]

theorem meaning (n : ℕ) (I : List ℕ) : panel n I = (I.map (Nat.choose n)).foldr Nat.gcd 0 := by
  simp [panel,FourColumns.joint,funext (correct n)]

def columns (n : ℕ) := (List.range (n/2)).map fun i => entry n (i+1)

theorem inside (n i : ℕ) (legalI : 0 < i ∧ i < n) : entry n i ∈ columns n := by
  have first (j : ℕ) (lo : 0 < j) (hi : j ≤ n/2) : entry n j ∈ columns n :=
    List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel lo]⟩
  by_cases le : i ≤ n/2
  · exact first i legalI.1 le
  have e : entry n i = entry n (n-i) := by rw [correct,correct,Nat.choose_symm (by omega)]
  rw [e]
  exact first _ (by omega) (by omega)

/-- For each proposed prime only ask about the coefficients that would eliminate it. -/
def away (n p : ℕ) := (columns n).filter fun c => c % p != 0

def scan (n : ℕ) (D : List ℕ) : ℕ → ℕ → Bool
  | 0, g => g == 1 || (FourColumns.next D g).isSome
  | k+1, g =>
    match FourColumns.next D g with
    | none => g == 1
    | some p => (away n p).all fun c => scan n D k (Nat.gcd g c)

theorem sound (n : ℕ) (D : List ℕ) (k g : ℕ) (pass : scan n D k g = true)
    (xs : List ℕ) (valid : xs ⊆ columns n) (size : xs.length ≤ k)
    (miss : ∀ p ∈ D, ¬p ∣ FourColumns.joint g xs) : FourColumns.joint g xs = 1 := by
  induction k generalizing g xs with
  | zero =>
    have e : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    cases h : FourColumns.next D g with
    | none => simpa [scan,h,FourColumns.joint] using pass
    | some p =>
      obtain ⟨mem,dvd⟩ := FourColumns.chosen h
      exact (miss p mem dvd).elim
  | succ k ih =>
    cases h : FourColumns.next D g with
    | none =>
      have e : g=1 := by simpa [scan,h] using pass
      exact Nat.dvd_one.mp (e ▸ ((FourColumns.divisor xs (FourColumns.joint g xs) g).mp
        (dvd_refl _)).1)
    | some p =>
      obtain ⟨mem,dvd⟩ := FourColumns.chosen h
      have lost : ¬∀ i ∈ xs, p ∣ i := fun q =>
        miss p mem ((FourColumns.divisor ..).mpr ⟨dvd,q⟩)
      push Not at lost
      obtain ⟨x,hx,out⟩ := lost
      obtain ⟨ys,sub,len,eq⟩ := FourColumns.consume hx g
      rw [eq] at miss ⊢
      have off : x ∈ away n p := List.mem_filter.mpr
        ⟨valid hx,by simpa using mt Nat.dvd_of_mod_eq_zero out⟩
      simp only [scan,h,List.all_eq_true] at pass
      exact ih _ (pass x off) ys (List.Subset.trans sub valid) (by omega) miss

theorem works {n k : ℕ} {D : List ℕ}
    (prime : PrimeRoutes.valid D.toFinset) (good : scan n D k 0 = true) : serves n k D.toFinset := by
  intro I ok bad
  by_contra! none
  apply bad
  apply sound n D k 0 good
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact inside n i (ok.2 i hi)
  · simpa using ok.1
  · intro p hp
    have mem := List.mem_toFinset.mpr hp
    exact none p mem (prime p mem)

#print axioms meaning
#print axioms works

end PrimeWorkshop.Growth
