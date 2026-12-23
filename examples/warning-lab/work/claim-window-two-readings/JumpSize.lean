import Continue
namespace Window.Samples
open Window.K Window.Warning

-- Whenever the two readings certify stability, we know the exact width
-- selected by the linear test and can decide if there is a solution.
theorem Stable.route_iff {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (j : ℕ) (cap : v+j ≤ 2*a+2) :
    2^v ∣ ways r k ↔ route k m a r (v+j) = some (reverseDigits k m a r v 0 j,j) := by
  let t := reverseDigits k m a r v 0 j
  have small : t < 2^j := reverse_lt _ _ _ _ _ _ _
  have solve (x : ℕ) : 2^(v+j) ∣ ways (r+stride m a*x) k ↔
      2^v ∣ ways r k ∧ x%2^j = t := by
    rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
    exact h.read_iff hi 0 j x
  constructor
  · intro ok
    obtain ⟨u,e,path,e1⟩ := (route_spec _ _ _ _ _ _ hi cap).mp
      ((solve t).mpr ⟨ok,Nat.mod_eq_of_lt small⟩)
    have e2 := (solve u).mp (first_free hi cap path).1
    have lt : t ≤ u := by rw [←show u%2^j=t from e2.2];exact Nat.mod_le _ _
    have back : u ≤ t := by rw [←e1];exact Nat.mod_le _ _
    have ep := le_antisymm back lt
    rw [ep] at path
    have f : ∀ x, x%2^e=t ↔ x%2^j=t := by
      intro x
      rw [← route_unique _ _ _ _ _ _ _ hi cap path,solve,and_iff_right ok]
    have le (b c : ℕ) (s : t < 2^b) (eq : (t+2^b)%2^c=t) : c ≤ b := by
      by_contra! gt
      have pow := Nat.pow_le_pow_right (by decide : 0<2) gt
      rw [Nat.pow_succ] at pow
      have := Nat.two_pow_pos b
      rw [Nat.mod_eq_of_lt (by omega : t+2^b < 2^c)] at eq
      omega
    have u0 := route_bound path
    have w : e=j := le_antisymm
      (le _ _ small ((f _).mpr (by rw [Nat.add_mod_right,Nat.mod_eq_of_lt small])))
      (le _ _ u0 ((f _).mp (by rw [Nat.add_mod_right,Nat.mod_eq_of_lt u0])))
    rwa [w] at path
  · intro p
    exact ((solve t).mp (first_free hi cap p).1).1

theorem Stable.dies_iff {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (j : ℕ) (cap : v+j ≤ 2*a+2) :
    route k m a r (v+j) = none ↔ ¬ 2^v ∣ ways r k := by
  constructor
  · intro path ok
    rw [(h.route_iff hi j cap).mp ok] at path
    contradiction
  · intro bad
    apply (route_empty _ _ _ _ _ hi cap).mpr
    intro t ht
    exact bad (Nat.modEq_zero_iff_dvd.mp ((h.read_iff hi 0 j t).mp
      (Nat.modEq_zero_iff_dvd.mpr ht)).1)

theorem dyadic_jump (m a r : ℕ) (ok : 2^a ∣ ways r (2^m)) :
    route (2^m) m a r (2*a+2) =
      some (reverseDigits (2^m) m a r a 0 (a+2),a+2) := by
  have hi : 2^m < 2*2^m := by have := Nat.two_pow_pos m; omega
  have e := ((dyadic_stable m a r).route_iff hi (a+2) (by omega)).mp ok
  rwa [show a+(a+2)=2*a+2 by omega] at e

-- Always begin a stage at precision a = 0. The unbounded precision
-- schedule concerns locating multiples. It is separate from a hit test.
def precision (j : ℕ) := 2^(j+1)-2

theorem precision_next (j : ℕ) : precision (j+1) = 2*precision j + 2 := by
  unfold precision
  have h : 2 ≤ (2:ℕ)^(j+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j+1)
  rw [Nat.pow_succ _ (j+1)]
  omega

end Window.Samples
