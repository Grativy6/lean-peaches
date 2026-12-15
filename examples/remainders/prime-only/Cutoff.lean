import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! A fixed observation. For a nonempty list, knowing all forced answers
and their values distinguishes a particular answer from an open one. -/
namespace PrimeWorkshop.Small
variable {A : Type*}

def common (f : ℕ → A) (xs : List ℕ) (a : A) := ∀ x ∈ xs, f x = a

def agree (f : ℕ → A) (xs ys : List ℕ) :=
  (xs = [] ↔ ys = []) ∧ ∀ a, common f xs a ↔ common f ys a

def rem (p : ℕ) := fun x : ℕ ↦ x % p
def same (tests : ℕ → Prop) (xs ys : List ℕ) :=
  (xs = [] ↔ ys = []) ∧
    ∀ p, tests p → ∀ r, common (rem p) xs r ↔ common (rem p) ys r

def safe (tests : ℕ → Prop) (f : ℕ → A) :=
  ∀ xs ys, same tests xs ys → agree f xs ys

def small (q p : ℕ) := p.Prime ∧ p≤q

theorem extend {f : ℕ → A} {tests : ℕ → Prop} (h : safe tests f)
    {x z : ℕ} {xs : List ℕ} (mem : x ∈ xs) (all : common f xs (f x))
    (fits : ∀ p, tests p → common (rem p) xs (rem p x) → rem p z = rem p x) :
    f z = f x := by
  have keep : same tests xs (z::xs) := by
    refine ⟨by simp [List.ne_nil_of_mem mem], ?_⟩
    intro p hp r
    constructor
    · intro hr y hy
      rcases List.mem_cons.mp hy with rfl|hs
      · have hx := hr x mem
        exact (fits p hp (by rw [hx]; exact hr)).trans hx
      · exact hr y hs
    · exact fun h y hy ↦ h y (List.mem_cons_of_mem _ hy)
  exact ((h _ _ keep).2 _ |>.mp all) z List.mem_cons_self

/-- Two arguments of the same output among q+1 probes with spacing q#.
No prime above q divides the gap. -/
theorem collision [Fintype A] {q : ℕ} (bound : Fintype.card A ≤ q)
    (f : ℕ → A) (x : ℕ) :
    ∃ u v, f u=f v ∧ ∀ p : ℕ, p.Prime →
      (rem p u = rem p v ↔ p ≤ q) ∧ (p ≤ q → rem p u = rem p x) := by
  let t : Fin (q+1) → ℕ := fun i ↦ primorial q * i.val + x
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i ↦ f (t i))
    (by rw [Fintype.card_fin];omega)
  refine ⟨t i,t j,eq,?_⟩
  intro p hp
  have low (k : Fin (q+1)) (le : p ≤ q) : rem p (t k) = rem p x := by
    unfold rem t
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr le) k.val), zero_add, Nat.mod_mod]
  refine ⟨⟨?_,fun le ↦ (low i le).trans (low j le).symm⟩,low i⟩
  intro hit
  by_contra high
  have cop := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_primorial_iff.mp high)
  have h : primorial q * i.val ≡ primorial q * j.val [MOD p] :=
    Nat.ModEq.add_right_cancel' x hit
  have e := h.cancel_left_of_coprime cop
  exact ne (Fin.ext (e.eq_of_lt_of_lt (by omega) (by omega)))

theorem forced_period [Fintype A] {q : ℕ} (bound : Fintype.card A ≤ q)
    {f : ℕ → A} (h : safe Nat.Prime f) (x z : ℕ)
    (matchSmall : ∀ p, small q p → rem p z = rem p x) : f z = f x := by
  obtain ⟨u,v,e,check⟩ := collision bound f x
  have step (t : ℕ) (ht : ∀ p, small q p → rem p t = rem p x) : f t = f u := by
    apply extend h (xs:=[u,v]) (by simp) (by simp [common,e])
    intro p hp hr
    have le := (check p hp).1.mp (hr v (by simp)).symm
    exact (ht p ⟨hp,le⟩).trans ((check p hp).2 le).symm
  exact (step z matchSmall).trans (step x (by intros; rfl)).symm

theorem shift [Fintype A] {q : ℕ} (bound : Fintype.card A ≤ q)
    {f : ℕ → A} (h : safe Nat.Prime f) (x : ℕ) : f (x+primorial q) = f x := by
  apply forced_period bound h
  rintro p ⟨hp,le⟩
  simp [rem,Nat.add_mod,Nat.mod_eq_zero_of_dvd (hp.dvd_primorial_iff.mpr le)]

#print axioms collision
#print axioms forced_period
#print axioms shift
end PrimeWorkshop.Small
