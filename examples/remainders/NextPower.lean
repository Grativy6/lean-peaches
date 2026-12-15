import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic

/-! Two original rows suffice through any fixed prime depth. At the next
depth every original row can be necessary. The size claim concerns
subsets of the supplied rows, not an arbitrary encoding. -/
namespace PrimeWorkshop.NextPower

def product (s : Finset ℕ) := s.prod id
def row (s : Finset ℕ) (k p : ℕ) := product s ^ k * product (s.erase p)

structure Roster (s : Finset ℕ) : Prop where
  two : 2 ∈ s
  three : 3 ∈ s
  primes : ∀ p ∈ s, Nat.Prime p

/-- Support and exact answer at every prime power up to depth n. -/
def Accepts (v : ℕ → ℕ) (s : Finset ℕ) (m a : ℕ) :=
  s.Nonempty ∧ ∀ x ∈ s, v x % m = a

def Same (v : ℕ → ℕ) (s t : Finset ℕ) (n : ℕ) :=
  (s.Nonempty ↔ t.Nonempty) ∧
  ∀ p, Nat.Prime p → ∀ j, 0 < j → j ≤ n → ∀ a,
    (Accepts v s (p^j) a ↔ Accepts v t (p^j) a)

variable {s t : Finset ℕ} {p q k : ℕ}

theorem remove (hp : p ∈ s) : product s = p * product (s.erase p) :=
  (Finset.mul_prod_erase s id hp).symm

theorem restore (hp : p ∈ s) : p * row s k p = product s^(k+1) := by
  unfold row
  rw [pow_succ]
  calc
    _ = product s ^ k * (p * product (s.erase p)) := by ring
    _ = _ := by rw [←remove hp]

theorem missing_prime (h : Roster s) (hp : p ∈ s) :
    ¬p ∣ product (s.erase p) := by
  intro d
  obtain ⟨r,hr,div⟩ := ((Nat.prime_iff.mp (h.primes p hp)).dvd_finsetProd_iff id).mp d
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
  exact ne (((h.primes r mem).dvd_iff_eq (h.primes p hp).ne_one).mp div)

theorem own (h : Roster s) (hp : p ∈ s) : ¬ p^(k+1) ∣ row s k p := by
  intro d
  rw [row,remove hp,mul_pow,mul_assoc,←pow_succ,pow_succ p] at d
  have prime := h.primes p hp
  exact missing_prime h hp (prime.dvd_of_dvd_pow
    ((Nat.mul_dvd_mul_iff_left (pow_pos prime.pos k)).mp d))

theorem others (hp : p ∈ s) (ne : p ≠ q) : p^(k+1) ∣ row s k q := by
  have d : p ∣ product s := Finset.dvd_prod_of_mem id hp
  have e : p ∣ product (s.erase q) :=
    Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨ne,hp⟩)
  rw [pow_succ]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd d k) e

/-- 2 and 3 differ by one. If the corresponding rows agree, both
have zero residue, even when the modulus is composite. -/
theorem anchors (h : Roster s) {m : ℕ}
    (eq : row s k 2 ≡ row s k 3 [MOD m]) : m ∣ row s k 3 := by
  have lift := eq.mul_left 2
  rw [restore h.two,←restore (k:=k) h.three] at lift
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (2*row s k 3))
  rwa [show 2*row s k 3 + row s k 3 = 3 * row s k 3 by omega,Nat.add_zero]

theorem through (h : Roster s) (k : ℕ) : Same (row s k) s {2,3} k := by
  have ne : s.Nonempty := ⟨2,h.two⟩
  refine ⟨iff_of_true ne (by simp),?_⟩
  intro p prime j hj low a
  constructor
  · rintro ⟨_,all⟩
    exact ⟨by simp,by simpa using And.intro (all 2 h.two) (all 3 h.three)⟩
  · rintro ⟨_,all⟩
    have x := all 2 (by simp)
    have y := all 3 (by simp)
    have d : p^j ∣ row s k 3 := anchors h (show row s k 2 ≡ row s k 3 [MOD p^j] from x.trans y.symm)
    have dp : p ∣ row s k 3 := (dvd_pow_self p hj.ne').trans d
    have base : p ∣ product s :=
      prime.dvd_of_dvd_pow ((restore (k:=k) h.three) ▸ (dp.trans (Nat.dvd_mul_left _ 3)))
    refine ⟨ne,?_⟩
    intro r _
    have count : p^j ∣ row s k r :=
      ((pow_dvd_pow_of_dvd base j).trans (Nat.pow_dvd_pow _ low)).trans (Nat.dvd_mul_right _ _)
    exact (Nat.mod_eq_zero_of_dvd count).trans ((Nat.mod_eq_zero_of_dvd d).symm.trans y)

theorem every (h : Roster s) (sub : t ⊆ s) (ok : Same (row s k) s t (k+1)) : t = s := by
  apply Finset.Subset.antisymm sub
  intro p hp
  by_contra miss
  have test : Accepts (row s k) t (p^(k+1)) 0 :=
    ⟨ok.1.mp ⟨p,hp⟩,fun q hq => Nat.mod_eq_zero_of_dvd
      (others hp (fun eq => miss (eq ▸ hq)))⟩
  exact own h hp (Nat.dvd_of_mod_eq_zero
    (((ok.2 p (h.primes p hp) _ (by omega) le_rfl 0).mpr test).2 p hp))

theorem two_needed (h : Roster s) (depth : 0 < k) (ok : Same (row s k) s t k) :
    2 ≤ t.card := by
  by_contra! low
  have subsingle : t.card ≤ 1 := by omega
  obtain ⟨x, hx⟩ := ok.1.mp ⟨2,h.two⟩
  obtain ⟨q,large,prime⟩ := Nat.exists_infinite_primes (product s + 1)
  have exam : Accepts (row s k) t (q^1) (row s k x % (q^1)) :=
    ⟨⟨x,hx⟩,fun y hy => by rw [Finset.card_le_one.mp subsingle y hy x hx]⟩
  have eq := ((ok.2 q prime 1 (by decide) depth _).mpr exam).2
  have d : q^1 ∣ row s k 3 := anchors h ((eq 2 h.two).trans (eq 3 h.three).symm)
  rw [pow_one] at d
  have dv : q ∣ product s :=
    prime.dvd_of_dvd_pow ((restore (k:=k) h.three) ▸ (d.trans (Nat.dvd_mul_left _ 3)))
  have pos : 0 < product s := Finset.prod_pos (fun p hp => (h.primes p hp).pos)
  have := Nat.le_of_dvd pos dv
  omega

/-- A two-row optimum can jump to an arbitrarily large optimum when
one further exponent is admitted. No upper bound on row values is imposed. -/
theorem jump (n k : ℕ) (depth : 0 < k) :
    ∃ s : Finset ℕ, Roster s ∧ n ≤ s.card ∧ ({2,3} : Finset ℕ) ⊆ s ∧
      Same (row s k) s {2,3} k ∧
      (∀ t, Same (row s k) s t k → 2 ≤ t.card) ∧
      ∀ t ⊆ s, Same (row s k) s t (k+1) → t = s := by
  obtain ⟨p,pr,count⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq n
  let s := insert 2 (insert 3 p)
  have h : Roster s := by
    refine ⟨by simp [s],by simp [s],?_⟩
    intro q hq
    simp only [s,Finset.mem_insert] at hq
    rcases hq with rfl|rfl|h'
    · decide
    · decide
    · exact pr h'
  have sub : p ⊆ s := fun x hx => by simp [s,hx]
  exact ⟨s,h,count ▸ Finset.card_le_card sub,by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact h.two
    · exact h.three,
    through h k, fun _ e => two_needed h depth e,fun _ ss e => every h ss e⟩

end PrimeWorkshop.NextPower
