import Cleared

namespace Window.FalseRows
open Window.K Window.Settling

-- Any fixed bank of remainder tests can use one common modulus.
-- Multiplying by k! makes the ordinary count periodic modulo m.
theorem period (k m n y : ℕ) (h : n ≡ y [MOD k.factorial*m]) :
    ways n k ≡ ways y k [MOD m] := by
  apply Nat.ModEq.mul_left_cancel' (Nat.factorial_ne_zero k)
  rw [Nat.modEq_iff_dvd] at h ⊢
  rw [Nat.cast_mul k.factorial (ways y k),Nat.cast_mul k.factorial (ways n k),
      ←cleared_at,←cleared_at]
  apply dvd_trans h
  have v := dvd_trans (dvd_pow_self ((y:ℤ)-n) (by decide : 2≠0))
    (Window.Settling.remainder (cleared k) n y)
  exact (dvd_sub_left (dvd_mul_right _ _)).mp v

theorem above (k : ℕ) (hk : 0<k) (y : ℕ) : y < ways y k := by
  cases k with
  | zero => omega
  | succ k =>
    induction y with
    | zero => exact positive _ _
    | succ y ih =>
      rw [ways]
      have := positive y k
      omega

-- A strictly larger count that agrees modulo twice the old count
-- is a nontrivial odd multiple of it.
theorem odd_copy {a b : ℕ} (larger : a<b) (same : a ≡ b [MOD 2*a]) :
    ∃ q, 0<q ∧ b=a*(2*q+1) := by
  obtain ⟨q,h⟩ := (Nat.modEq_iff_dvd' larger.le).mp same
  refine ⟨q,?_,?_⟩
  · by_contra! he
    rw [show q=0 by omega,mul_zero] at h
    omega
  · calc
      b = 2*a*q+a := by omega
      _ = _ := by ring

theorem fails {a b : ℕ} (larger : a<b) (same : a ≡ b [MOD 2*a]) (p : ℕ) :
    b ≠ 2^p := by
  obtain ⟨q,hq,h⟩ := odd_copy larger same
  have odd : Odd (2*q+1) := ⟨q,rfl⟩
  intro e
  have dv : 2*q+1 ∣ 2^p := by rw [←e,h]; exact dvd_mul_left _ _
  have := ((Nat.coprime_two_right.mpr odd).pow_right p).eq_one_of_dvd dv
  omega

def step (k m n : ℕ) := k.factorial*(m*(2*ways n k))
def later (k m n j : ℕ) := n+step k m n*(j+1)

theorem step_pos (k n : ℕ) {m : ℕ} (hm : 0<m) :
    0<step k m n := Nat.mul_pos (Nat.factorial_pos k)
  (Nat.mul_pos hm (Nat.mul_pos (by decide) (positive n k)))

def imitates (k m n y : ℕ) :=
  n%m=y%m ∧ ways n k%m=ways y k%m ∧
  (∃ q, 0<q ∧ ways y k=ways n k*(2*q+1)) ∧ ∀ p, ways y k≠2^p

theorem copy {k m : ℕ} (hk : 0<k) (hm : 0<m) (n j : ℕ) :
    n+j+1 ≤ later k m n j ∧ imitates k m n (later k m n j) := by
  have pos := step_pos k n hm
  have low : n+j+1 ≤ later k m n j := by
    have := Nat.le_mul_of_pos_left (j+1) pos
    unfold later
    omega
  have large : ways n k < ways (later k m n j) k := by
    have big : ways n k ≤ step k m n :=
      (show ways n k ≤ 2*ways n k by omega).trans
        ((Nat.le_mul_of_pos_left _ hm).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)))
    exact (big.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans (Nat.le_add_left _ n))).trans_lt (above _ hk _)
  have eq : n ≡ later k m n j [MOD step k m n] :=
    (Nat.add_mul_mod_self_left n (step k m n) (j+1)).symm
  have h := period _ _ _ _ eq
  have a := Nat.ModEq.of_dvd (dvd_mul_left _ _) h
  exact ⟨low, Nat.ModEq.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) eq,
    Nat.ModEq.of_dvd (dvd_mul_right _ _) h, odd_copy large a, fails large a⟩

end Window.FalseRows
