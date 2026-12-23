import FullBranch
namespace Window.Samples
open Window.K Window.Warning

private theorem digit (x y d : ℕ) (h : x ≡ y [MOD 2^d]) :
    x ≡ y [MOD 2^(d+1)] ∨ x+2^d ≡ y [MOD 2^(d+1)] := by
  rw [Nat.modEq_iff_dvd] at h
  rw [Nat.modEq_iff_dvd,Nat.modEq_iff_dvd]
  obtain ⟨z,hz⟩ := h
  push_cast at hz ⊢
  rcases Int.even_or_odd z with ⟨j,e⟩|⟨j,e⟩
  · left
    exact ⟨j,by rw [hz,e];ring⟩
  · right
    exact ⟨j,by rw [←sub_sub,hz,e];ring⟩

def reverseDigits (k m a r v y : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 =>
    let x := reverseDigits k m a r v y b
    if (along (r+stride m a*x) k).2%2^(v+b+1) = y%2^(v+b+1) then x else x+2^b

theorem reverse_lt (k m a r v y b : ℕ) : reverseDigits k m a r v y b < 2^b := by
  induction b with
  | zero => simp [reverseDigits]
  | succ b ih =>
    rw [reverseDigits,Nat.pow_succ]
    dsimp only
    split <;> omega

theorem Stable.reach {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (y b : ℕ) (ok : ways r k ≡ y [MOD 2^v]) :
    reading k m a r (reverseDigits k m a r v y b) ≡ y [MOD 2^(v+b)] := by
  induction b with
  | zero => simpa only [reading,reverseDigits,Nat.mul_zero,Nat.add_zero] using ok
  | succ b ih =>
    let t := reverseDigits k m a r v y b
    rw [reverseDigits]
    simp only [along_exact]
    split
    · assumption
    · rename_i bad
      have flip := (digit _ _ _ ih).resolve_left bad
      have step := (h.move hi t).tick hi b
      unfold reading
      rw [Nat.mul_add,←Nat.add_assoc r]
      exact step.trans flip

theorem Stable.read_iff {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (y b x : ℕ) :
    reading k m a r x ≡ y [MOD 2^(v+b)] ↔
      ways r k ≡ y [MOD 2^v] ∧ x%2^b=reverseDigits k m a r v y b := by
  constructor
  · intro eq
    have same := (h.public hi x).symm.trans (eq.of_dvd (Nat.pow_dvd_pow _ (by omega : v≤v+b)))
    have e := (h.precision hi _ _ _).mp (eq.trans (h.reach hi y b same).symm)
    exact ⟨same,Eq.trans e (Nat.mod_eq_of_lt (reverse_lt _ _ _ _ _ _ _))⟩
  · rintro ⟨same,e⟩
    have mod : x ≡ reverseDigits k m a r v y b [MOD 2^b] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt (reverse_lt _ _ _ _ _ _ _)]
      exact e
    exact ((h.precision hi _ _ _).mpr mod).trans (h.reach hi _ _ same)

theorem Stable.unique {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (y b : ℕ) (ok : ways r k ≡ y [MOD 2^v]) :
    ∃! x : ℕ, x < 2^b ∧ reading k m a r x ≡ y [MOD 2^(v+b)] := by
  refine ⟨_,⟨reverse_lt k m a r v y b,h.reach hi _ _ ok⟩,?_⟩
  intro x hx
  exact (Nat.mod_eq_of_lt hx.1).symm.trans ((h.read_iff hi _ _ _).mp hx.2).2

-- At a=0 the older response test is recovered.
theorem responsive (k m a r : ℕ) (hi : k < 2*2^m)
    (odd : Lift.response (2^m) r k % 2 = 1) : Stable k m a r a := by
  have h := Lift.step m k r 0 a hi
  rw [Nat.zero_add,odd,Nat.mul_one,Lift.column,Lift.column,Nat.mul_zero,Nat.add_zero,
    ←Nat.pow_add] at h
  refine ⟨by omega,Nat.ModEq.add_left_cancel' (ways r k) ?_⟩
  rw [slope,Nat.add_sub_of_le (ways_mono_runs _ _ _ (by omega))]
  exact h

theorem dyadic_stable (m a r : ℕ) : Stable (2^m) m a r a := by
  apply responsive
  · have := Nat.two_pow_pos m;omega
  · simp [Lift.response,zero_limit]

end Window.Samples
