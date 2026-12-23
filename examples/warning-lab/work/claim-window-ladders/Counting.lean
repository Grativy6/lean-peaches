import ShortList
import Atlas
namespace Window.Rung
open Window.K Window.Warning Window.Census Window.Samples Finset

theorem sparse_all {k B c J : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (s : Finset ℕ) (claims : ∀ n ∈ s, n < 2^(k.log2+precision J) ∧
      2^B ≤ ways n k ∧ Extra n k) : s.card ≤ k*(J+1) :=
  (sparse hk ok s claims).trans (Nat.mul_le_mul_right _ (at_most_k (by omega) ok))

theorem bound_all {k B c J : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (early : B ≤ 2*k) (s : Finset ℕ)
    (claims : ∀ n ∈ s, n < 2^(k.log2+precision J) ∧ Extra n k) : s.card ≤ k*(J+1) := by
  apply sparse_all (J:=J) hk ok
  intro n hn
  obtain ⟨lt,h⟩ := claims n hn
  exact ⟨lt,Nat.le_of_dvd (positive _ _) (dvd_trans (Nat.pow_dvd_pow _ early)
    (halfway_divides _ _ h)),h⟩

-- Among low counts there is at most one hit per exponent.
theorem all_prices {k B c J : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (s : Finset ℕ) (claims : ∀ n ∈ s, n < 2^(k.log2+precision J) ∧ Extra n k) :
    s.card ≤ B+k*(J+1) := by
  let low := s.filter fun n => ways n k < 2^B
  let rest := s.filter fun n => ¬ways n k < 2^B
  have upper : rest.card ≤ k*(J+1) := by
    apply sparse_all (J:=J) hk ok
    intro n hn
    obtain ⟨mem,high⟩ := mem_filter.mp hn
    exact ⟨(claims _ mem).1,le_of_not_gt high,(claims _ mem).2⟩
  have lower : low.card ≤ B := by
    rw [←card_range B]
    apply card_le_card_of_injOn (fun n => (ways n k).log2)
    · intro n hn
      exact mem_range.mpr ((Nat.log2_lt (positive n k).ne').mpr (mem_filter.mp hn).2)
    intro x hx y hy eq
    obtain ⟨_,i,a⟩ := (power_iff _ _).mp (claims x (mem_filter.mp hx).1).2
    obtain ⟨_,j,b⟩ := (power_iff _ _).mp (claims y (mem_filter.mp hy).1).2
    dsimp only at eq
    rw [a,b,Nat.log2_two_pow,Nat.log2_two_pow] at eq
    have same : ways x k = ways y k := by rw [a,b,eq]
    exact le_antisymm (le_of_not_gt fun lt => (Lift.strict_runs k _ _ (by omega) lt).ne same.symm)
      (le_of_not_gt fun lt => (Lift.strict_runs k _ _ (by omega) lt).ne same)
  have sum : low.card + rest.card = s.card := card_filter_add_card_filter_not _
  omega

end Window.Rung
