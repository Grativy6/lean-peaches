import Together
namespace Window.Menu
open Window.Growing Window.K Window.Warning

/-- All the histories in this statement can be required to cross any
    specified sequence of lower bounds on run counts. -/
def Copies (m k b : ℕ) :=
  ∀ lower : ℕ → ℕ, ∃ rows, History m k (2^b) rows ∧
    ∀ d, lower d < rows d ∧ 2^b < ways (rows d) k ∧
      ways (rows d) k ≡ 2^b [MOD 2^(b+1)] ∧ ¬ Extra (rows d) k

def Realizes (k b : ℕ) := ∃ n>k, ways n k=2^b

variable {m p k a n b i j : ℕ}

theorem miss (high : 2^b < ways n k)
    (low : ways n k ≡ 2^b [MOD 2^(b+1)]) : ¬ Extra n k := by
  intro actual
  obtain ⟨_,u,e⟩ := (power_iff _ _).mp actual
  rw [e] at high low
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp high
  have dvd := (low.dvd_iff (dvd_refl _)).mp (Nat.pow_dvd_pow 2 le)
  exact Nat.not_succ_le_self _ ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp dvd)

theorem above_row (hk : 0<k) (n : ℕ) : n<ways n k := by
  induction n with
  | zero => exact positive _ _
  | succ n ih => exact Nat.succ_lt_succ ih |>.trans_le (grows n k hk)

theorem Room.copies (r : Room k a p) (hk : 0<k) (odd : Odd p) (s : ℕ)
    (same : 2^b ≡ ways a k [MOD r.fee]) : Copies (2^s*p) k b := by
  intro lower
  obtain ⟨f,g,t⟩ := r.sequence hk odd s (b+1) _ same (fun d => max (lower d) (2^b))
  refine ⟨f,g,?_⟩
  intro d
  obtain ⟨w,z⟩ := t d
  have high := ((le_max_right _ _).trans_lt w).trans (above_row hk _)
  have low := (z.binary_ok hk).of_dvd (Nat.pow_dvd_pow _ (Nat.le_add_right _ _))
  exact ⟨(le_max_left _ _).trans_lt w,high,low,miss high low⟩

theorem Room.returns (r : Room k a p) (hk : 0<k) (odd : Odd p) (s : ℕ)
    (initial : ways a k=2^b) (period : 2^i ≡ 1 [MOD r.fee])
    (j : ℕ) : Copies (2^s*p) k (b+i*j) := by
  apply r.copies hk odd
  rw [initial,pow_add,pow_mul]
  simpa only [one_pow,mul_one] using (period.pow j).mul_left (2^b)

/-- Every actual power at or beyond the allowance seeds an arithmetic
    progression which no amount of precision in base m can rule out. -/
theorem progression (hk : 0<k) (hm : 0<m) (lo : k≤a) (initial : ways a k=2^b) :
    ∃ t>0, ∀ j : ℕ, Copies m k (b+t*j) := by
  have odd : Odd (oddTail m) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hm.ne')
  obtain ⟨r,h⟩ := odd_room k a _ hk lo odd
  refine ⟨r.fee.totient,Nat.totient_pos.mpr r.paid,fun j => ?_⟩
  have h1 := r.returns hk odd (m.factorization 2) initial
    (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr h)) j
  rwa [tail_eq] at h1

theorem around_half (hk : 0<k) (hm : 0<m) :
    ∃ t>0, ∀ j : ℕ, Copies m k (2*k+t*j) :=
  progression hk hm (a:=2*k+1) (by omega) (odd_half k).1

end Window.Menu
