import Pair
import Upgrade

/-! A finite check once the period is justified. The bound measures
how many different answers are possible, not how they are named. -/
namespace PrimeWorkshop.Small
variable {A : Type*} {q : ℕ} {f : ℕ → A}

def table (q : ℕ) (f : ℕ → A) :=
  ∀ u < primorial q, ∀ v < primorial q, ∀ z < primorial q, f v = f u →
    (∀ p, small q p → rem p v = rem p u → rem p z = rem p u) → f z = f u

theorem finite_iff [Fintype A] (bound : Fintype.card A ≤ q) :
    safe Nat.Prime f ↔ (∀ n, f (n%primorial q) = f n) ∧ table q f := by
  have reduced (n p : ℕ) (hp : small q p) :
      rem p (n%primorial q) = rem p n :=
    Nat.mod_mod_of_dvd n (hp.1.dvd_primorial_iff.mpr hp.2)
  constructor
  · intro safeAll
    refine ⟨fun n ↦ forced_period bound safeAll n _ (reduced n),?_⟩
    intro u _ v _ z _ sameV
    exact pair_needed ((small_iff bound).mp safeAll) u v z sameV
  · rintro ⟨period,grid⟩
    apply (small_iff bound).mpr
    apply pair_iff.mpr
    intro u v z eq old
    have inside (n : ℕ) := Nat.mod_lt n (primorial_pos q)
    rw [← period z, ← period u]
    apply grid _ (inside u) _ (inside v) _ (inside z) (by rwa [period,period])
    intro p hp
    rw [reduced _ _ hp, reduced _ _ hp, reduced _ _ hp]
    exact old p hp

theorem two_answers (g : ℕ → Bool) :
    safe Nat.Prime g ↔ ∀ n, g (n+2) = g n := by
  constructor
  · exact fun h n ↦ by simpa using shift (q:=2) (by decide) h n
  intro h
  have rule (n : ℕ) : g n = g (n%2) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases lt : n < 2
      · rw [Nat.mod_eq_of_lt lt]
      · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
        rw [h, Nat.add_mod_right]
        exact ih _ (by omega)
  apply pair_iff.mpr
  intro u v z sameF old
  rw [rule z,rule u]
  by_cases eq : z%2=u%2
  · rw [eq]
  have dif : v%2 ≠ u%2 := fun e ↦ eq (old 2 Nat.prime_two e)
  have rest : z%2=v%2 := by omega
  exact (congrArg g rest).trans ((rule v).symm.trans (sameF.trans (rule u)))

/-- For a numeric edit, use the output prime p itself as the answer count. -/
def digit (f : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) : Fin p := at_prime p (f n)

theorem per_prime (f : ℕ → ℕ) (p : ℕ) [Fact p.Prime] :
    safe Nat.Prime (fun x ↦ f x % p) ↔
    (∀ n, digit f p (n%primorial p)=digit f p n) ∧ table p (digit f p) := by
  rw [← finite_iff (by simp : Fintype.card (Fin p) ≤ p)]
  constructor
  · intro h xs ys old
    refine ⟨old.1,fun a ↦ ?_⟩
    simpa only [common,digit,at_prime,Fin.ext_iff] using (h _ _ old).2 a.val
  · intro h xs ys old
    have tr : agree (fun x ↦ (digit f p x).val) xs ys := by
      have go (ls : List ℕ) (r : ℕ) :
          common (fun x ↦ (digit f p x).val) ls r ↔
          ls = [] ∨ ∃ z : Fin p, z.val = r ∧ common (digit f p) ls z := by
        constructor
        · intro sameV
          by_cases e : ls=[]
          · exact .inl e
          obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ e
          exact .inr ⟨_,sameV x hx,fun y hy ↦ Fin.ext ((sameV _ hy).trans (sameV x hx).symm)⟩
        · rintro (rfl|⟨z,rfl,t⟩)
          · simp [common]
          · exact fun x hx ↦ congrArg Fin.val (t _ hx)
      refine ⟨old.1,fun a ↦ ?_⟩
      simp only [go,old.1,(h _ _ old).2]
    exact tr

#print axioms finite_iff
#print axioms two_answers
#print axioms per_prime
end PrimeWorkshop.Small
