import RightTriangle

namespace Window.PrimeBand
open Window.K Window.Warning Window.Growing

variable {p k n s j : ℕ}

theorem factorial_free (prime : Nat.Prime p) (low : k < p) :
    p.Coprime k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    exact Nat.Coprime.mul_right (prime.coprime_iff_not_dvd.mpr
      (fun h => low.not_ge (Nat.le_of_dvd (Nat.succ_pos _) h))) (ih (by omega))

theorem reduces (prime : Nat.Prime p) (odd : Odd p) (low : k < p) (n : ℕ) :
    ways n k ≡ ways (n%p) k [MOD p] :=
  mod_coprime odd (factorial_free prime low) (Nat.mod_modEq n p).symm

theorem cycle_length (prime : Nat.Prime p) (odd : Odd p) :
    2^(p-1) ≡ 1 [MOD p] := by
  rw [←Nat.totient_prime prime]
  exact Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)

theorem boundary (prime : Nat.Prime p) (odd : Odd p) (fit : k+s+1=p) :
    ways (p-1) k ≡ (s+1)%2 [MOD p] := by
  have parity := odd
  obtain ⟨r,hr⟩ := parity
  induction k generalizing s with
  | zero => rw [zero_limit,show (s+1)%2=1 by omega]
  | succ k ih =>
    have sum : ways (p-1) (k+1)+ways (p-1) k ≡ 1 [MOD p] := by
      have a := reduces prime odd (by omega : k+1<p) p
      rw [Nat.mod_self,show ways 0 (k+1)=1 by rfl] at a
      rwa [←show ways (p-1+1) (k+1)=ways (p-1) (k+1)+ways (p-1) k by rfl,
        show p-1+1=p by omega]
    apply Nat.ModEq.add_right_cancel (ih (s:=s+1) (by omega))
    rw [show (s+1)%2+(s+1+1)%2=1 by omega]
    exact sum

theorem crest (prime : Nat.Prime p) (odd : Odd p) (fit : k+s+1=p) :
    (2:ℤ)^s*(ways k k:ℤ) ≡ 1 [ZMOD (p:ℤ)] := by
  rw [saturated _ _ le_rfl]
  push_cast
  rw [←pow_add,show s+k=p-1 by omega]
  exact_mod_cast cycle_length prime odd

-- No division inside the triangle. The multiplier 2^j is kept throughout.
theorem band (prime : Nat.Prime p) (odd : Odd p) (fit : k+s+1=p) (le : j≤s) :
    (2:ℤ)^j*(ways (p-1-j) k:ℤ) ≡ turn s j [ZMOD (p:ℤ)] := by
  induction s generalizing k j with
  | zero =>
    rw [show j=0 by omega,diagonal,show p-1-0=k by omega]
    exact crest prime odd fit
  | succ s ih =>
    cases j with
    | zero =>
      rw [right,pow_zero,one_mul,Nat.sub_zero]
      exact Int.natCast_modEq_iff.mpr (boundary prime odd fit)
    | succ j =>
      by_cases h : j=s
      · subst j
        rw [diagonal,show p-1-(s+1)=k by omega]
        exact crest prime odd fit
      have up : k+1+s+1=p := by omega
      have left := ih (k:=k+1) (j:=j) up (by omega)
      have earlier := ih (k:=k+1) (j:=j+1) up (by omega)
      have eq := (left.mul_left 2).sub earlier
      rw [recurse (by omega : j < s)]
      apply Int.ModEq.trans _ eq
      rw [show p-1-j=p-1-(j+1)+1 by omega,ways,Nat.cast_add,pow_succ]
      unfold Int.ModEq
      ring_nf

end Window.PrimeBand
