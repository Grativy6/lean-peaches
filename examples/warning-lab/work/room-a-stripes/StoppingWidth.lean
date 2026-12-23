import ReflectedPrice

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

/-- At E low bits subtraction first has room for the whole address.
    The readings already fixed by the small windows start at 19. -/
structure Stops (A x E : ℕ) : Prop where
  minimum : 19 ≤ E
  hit : A ≤ x%2^E
  first : ∀ i, 19 ≤ i → i < E → x%2^i < A

variable {E F : ℕ}

theorem residue_grows (x : ℕ) (le : i ≤ j) : x%2^i ≤ x%2^j := by
  have h := Nat.mod_le (x%2^j) (2^i)
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le)] at h

theorem Stops.at_or_above (s : Stops A x E) (early : 19 ≤ i) :
    A ≤ x%2^i ↔ E ≤ i := by
  constructor
  · intro h
    by_contra! low
    exact (s.first i early low).not_ge h
  exact fun le => s.hit.trans (residue_grows x le)

theorem Stops.unique (s : Stops A x E) (t : Stops A x F) : E=F :=
  le_antisymm ((s.at_or_above t.minimum).mp t.hit) ((t.at_or_above s.minimum).mp s.hit)

theorem Stops.copy (s : Stops A x E) (same : x%2^E=y%2^E) : Stops A y E := by
  refine ⟨s.minimum,same ▸ s.hit,fun i lo hi => ?_⟩
  rw [← Deep.trim hi.le same]
  exact s.first _ lo hi

theorem reaches (c : Choice A b β x C D W) :
    ∃ E ≤ W-6, Stops A x E := by
  have h : ∃ e, 19 ≤ e ∧ A ≤ x%2^e := ⟨W-6,by have := c.prices;omega,c.inside⟩
  have old := Nat.find_spec h
  have stop : Stops A x (Nat.find h) := by
    refine ⟨old.1,old.2,fun i lo hi => ?_⟩
    by_contra! enough
    exact (Nat.find_min h hi) ⟨lo,enough⟩
  exact ⟨_,(stop.at_or_above (by have := c.prices;omega)).mp c.inside,stop⟩

theorem Stops.before_end (stop : Stops A x E) (c : Choice A b β x C D W) :
    E ≤ W-6 := (stop.at_or_above (by have := c.prices;omega)).mp c.inside

/-- The reflection used by the two parity classes preserves the
    comparison with the address at every tested precision. -/
theorem reflected_test (big : 0 < A) (pair : Paired A e x y) :
    (A ≤ x%2^e ↔ A ≤ y%2^e) := by
  have left := Nat.mod_lt x (Nat.two_pow_pos e)
  have right := Nat.mod_lt y (Nat.two_pow_pos e)
  by_cases wide : A ≤ 2^e
  · change (x+y)%2^e=(A-1)%2^e at pair
    rw [Nat.mod_eq_of_lt (by omega : A-1 < 2^e),Nat.add_mod] at pair
    by_cases inside : x%2^e+y%2^e < 2^e
    · rw [Nat.mod_eq_of_lt inside] at pair
      omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at pair
    omega
  omega

theorem synchronized (big : 0 < A) (pair : Paired A e x y)
    (left : Stops A x E) (right : Stops A y F) (endY : F ≤ e) :
    E=F := by
  have le := (left.at_or_above right.minimum).mp
    ((reflected_test big (pair.reduce endY)).mpr right.hit)
  exact le_antisymm le ((right.at_or_above left.minimum).mp
    ((reflected_test big (pair.reduce (le.trans endY))).mp left.hit))

end Stripes.BorrowTime
