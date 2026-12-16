import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-! Fixed sets of prime labels for the gcd-one question on Pascal rows.
The projection is chosen once for all column budgets. -/

namespace PrimeWorkshop.Frontier

abbrev Roster := Finset ℕ
def inside (n i : ℕ) := 0 < i ∧ i < n
def valid (n k : ℕ) (I : List ℕ) := I.length ≤ k ∧ ∀ i ∈ I, inside n i
def value (n : ℕ) (I : List ℕ) := (I.map (Nat.choose n)).foldr Nat.gcd 0
def serves (n k : ℕ) (D : Roster) :=
  ∀ I, valid n k I → value n I ≠ 1 → ∃ p ∈ D, Nat.Prime p ∧ p ∣ value n I

def best (n k : ℕ) (D : Roster) :=
  serves n k D ∧ ∀ E, serves n k E → D.card ≤ E.card

def chain (n : ℕ) :=
  ∃ D : ℕ → Roster, Monotone D ∧ ∀ k, best n k (D k)

def bestIn (n k : ℕ) (S D : Roster) :=
  D ⊆ S ∧ serves n k D ∧ ∀ E ⊆ S, serves n k E → D.card ≤ E.card

def chainIn (n : ℕ) (S : Roster) :=
  ∃ D : ℕ → Roster, Monotone D ∧ ∀ k, bestIn n k S (D k)

/-- Every prime has a representative with at least its column support.
Nonprime inputs need no representatives as they cannot serve. -/
def reduction (n : ℕ) (S : Roster) :=
  ∀ p : ℕ, p.Prime → ∃ q ∈ S, Nat.Prime q ∧
    ∀ i, inside n i → p ∣ Nat.choose n i → q ∣ Nat.choose n i

theorem common (n p : ℕ) (I : List ℕ) :
    p ∣ value n I ↔ ∀ i ∈ I, p ∣ Nat.choose n i := by
  induction I with
  | nil => simp [value]
  | cons x xs ih =>
    change p ∣ Nat.gcd (n.choose x) (value n xs) ↔ _
    rw [Nat.dvd_gcd_iff,ih,List.forall_mem_cons]

theorem bound {n p i : ℕ} (pr : Nat.Prime p) (le : i ≤ n)
    (div : p ∣ Nat.choose n i) : p ≤ n := by
  apply pr.dvd_factorial.mp
  rw [←Nat.choose_mul_factorial_mul_factorial le]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div _) _

variable {n k : ℕ} {D S : Roster}

theorem nonempty (ok : serves n k D) : D.Nonempty := by
  obtain ⟨p,hp,_⟩ := ok [] (by simp [valid]) (by simp [value])
  exact ⟨p,hp⟩

/-- The lift from a full list into a finite pool does not need a bound
on the sizes of candidate prime labels in the original problem. -/
theorem project (h : reduction n S) :
    ∃ f : ℕ → ℕ, (∀ p, f p ∈ S) ∧
      ∀ (k : ℕ) (D : Roster), serves n k D → serves n k (D.image f) := by
  classical
  have expanded (p : ℕ) : ∃ q ∈ S, Nat.Prime q ∧
      (Nat.Prime p → ∀ i, inside n i → p ∣ n.choose i → q ∣ n.choose i) := by
    by_cases prime : Nat.Prime p
    · obtain ⟨q,mem,pq,d⟩ := h p prime
      exact ⟨q,mem,pq,fun _ => d⟩
    obtain ⟨q,mem,pq,_⟩ := h 2 Nat.prime_two
    exact ⟨q,mem,pq,fun e => (prime e).elim⟩
  choose f hf pr map using expanded
  refine ⟨f,hf,?_⟩
  intro b B ok I legal bad
  obtain ⟨p,mem,pp,d⟩ := ok I legal bad
  exact ⟨f p,Finset.mem_image_of_mem _ mem,pr _,
    (common ..).mpr fun i hi => map p pp i (legal.2 i hi) ((common ..).mp d i hi)⟩

theorem unrestricted (h : reduction n S) (ok : bestIn n k S D) : best n k D := by
  obtain ⟨f,hf,map⟩ := project h
  refine ⟨ok.2.1,?_⟩
  intro E good
  have sub : E.image f ⊆ S := by
    intro y hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
    exact hf p
  exact (ok.2.2 _ sub (map _ _ good)).trans Finset.card_image_le

/-- If projection ever coalesced two optimal labels, it would supply
a cheaper solution to the original problem. -/
theorem size_fixed {f : ℕ → ℕ} (ok : best n k D) (passes : serves n k (D.image f)) :
    (D.image f).card = D.card :=
  le_antisymm Finset.card_image_le (ok.2 _ passes)

theorem price_iff (h : reduction n S) (k b : ℕ) :
    (∃ E : Roster, serves n k E ∧ E.card ≤ b) ↔
    ∃ E ⊆ S, serves n k E ∧ E.card ≤ b := by
  obtain ⟨f,hf,map⟩ := project h
  constructor
  · rintro ⟨E,e,le⟩
    refine ⟨E.image f,?_,map _ _ e,Finset.card_image_le.trans le⟩
    intro y hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
    exact hf p
  rintro ⟨E,_,e,le⟩
  exact ⟨E,e,le⟩

theorem chain_iff (h : reduction n S) : chain n ↔ chainIn n S := by
  constructor
  · rintro ⟨L,m,opt⟩
    obtain ⟨f,hf,map⟩ := project h
    refine ⟨fun k => (L k).image f,fun _ _ le => Finset.image_subset_image (m le),?_⟩
    intro b
    refine ⟨?_,map b _ (opt b).1,fun E _ oe => Finset.card_image_le.trans ((opt b).2 _ oe)⟩
    intro y hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
    exact hf p
  rintro ⟨L,m,opt⟩
  exact ⟨L,m,fun b => unrestricted h (opt b)⟩

theorem powers (h : IsPrimePow n) (k : ℕ) : best n k {n.minFac} := by
  have all := Finset.dvd_gcd_iff.mp (Choose.minFac_dvd_gcd_choose_of_isPrimePow h)
  constructor
  · intro I hi _
    refine ⟨n.minFac,by simp,Nat.minFac_prime h.ne_one,(common ..).mpr ?_⟩
    intro i mem
    have := hi.2 i mem
    unfold inside at this
    exact all i (Finset.mem_Icc.mpr (by omega))
  exact fun E ok => by simpa using Finset.card_pos.mpr (nonempty ok)

theorem power_chain (h : IsPrimePow n) : chain n :=
  ⟨fun _ => {n.minFac},monotone_const,powers h⟩

end PrimeWorkshop.Frontier
