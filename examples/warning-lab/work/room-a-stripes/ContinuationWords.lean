import ContinuationMotion

noncomputable section
namespace Stripes.Continue
open Center Density Run Moments

variable {a n p d N x k y q : ℕ}

theorem Transfer.ordered (t : Transfer x a n p d) (fit : 2 ≤ N) (short : N < 2^d)
    (odd : Odd y) (same : x%2^d=k%2^d) (le : x ≤ k) (q : ℕ) :
    High (read k a d N y-read x a d N y) ((baseOrder d p+2+q:ℕ):ℤ) ↔
      x%2^(d+q)=k%2^(d+q) := by
  rcases le.eq_or_lt with eq|lt
  · subst k;simp [High]
  obtain ⟨u,ord⟩ := OrderTwo.exists_of_ne (show ((k-x:ℕ):ℤ)≠0 by omega)
  have div := (Nat.modEq_iff_dvd' le).mp (show x ≡ k [MOD 2^d] from same)
  have lower : d ≤ u := ord.le (by exact_mod_cast div)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le lower
  have jump := t.motion fit short odd ord
  rw [Nat.sub_add_cancel le] at jump
  change _ ↔ x ≡ k [MOD 2^(d+q)]
  rw [Nat.modEq_iff_dvd' le]
  constructor
  · intro hit
    have := jump.le hit
    exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) (show d+q ≤ d+s by omega)) ord.lower
  · intro dv
    have := ord.le (show (2:ℤ)^(d+q) ∣ ((k-x:ℕ):ℤ) by exact_mod_cast dv)
    exact jump.high.of_le (by omega)

theorem Transfer.same_bits (t : Transfer x a n p d) (fit : 2 ≤ N) (short : N < 2^d)
    (odd : Odd y) (same : x%2^d=k%2^d) (q : ℕ) :
    High (read k a d N y-read x a d N y) ((baseOrder d p+2+q:ℕ):ℤ) ↔
      x%2^(d+q)=k%2^(d+q) := by
  rcases le_total x k with le|le
  · exact t.ordered fit short odd same le q
  rw [eq_comm (a:=x%2^_),← (t.move same).ordered fit short odd same.symm le]
  exact ⟨fun h => by simpa using h.neg,fun h => by simpa using h.neg⟩

theorem Transfer.lift (t : Transfer x a n p d) (cover : tri (d+1) ≤ N) (short : N < 2^d)
    (i q : ℕ) : ∃ k < 2^(d+q), k%2^d=x%2^d ∧ checkAt k a d N p i q := by
  have fit : 2 ≤ N := by
    have := (tri_mono (by have := t.terms.1;omega : 2 ≤ d+1)).trans cover
    have : tri 2=3 := by decide
    omega
  induction q with
  | zero =>
    have same : x%2^d=(x%2^d)%2^d := (Nat.mod_mod _ _).symm
    exact ⟨_,Nat.mod_lt x (Nat.two_pow_pos d),same.symm,(t.move same).minimum cover short i⟩
  | succ q ih =>
    obtain ⟨k,small,rem,hit⟩ := ih
    have step := (t.move rem.symm).motion fit short (show Odd (1+2*i) from ⟨i,by omega⟩)
      (q:=q) (l:=2^(d+q)) (by rw [Nat.cast_pow,Nat.cast_ofNat];exact OrderTwo.pow _)
    rw [← Nat.add_assoc,pow_succ]
    by_cases done : checkAt k a d N p i (q+1)
    · exact ⟨k,by omega,rem,done⟩
    have extra : checkAt (2^(d+q)+k) a d N p i (q+1) := by
      unfold checkAt at *
      rw [← Nat.add_assoc,Nat.cast_add (baseOrder d p+2+q) 1,Nat.cast_one] at done ⊢
      simpa using cancel_equal step (visible hit done)
    have dv : 2^d ∣ 2^(d+q) := pow_dvd_pow _ (Nat.le_add_right _ _)
    exact ⟨2^(d+q)+k,by omega,by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,zero_add,Nat.mod_mod,rem],extra⟩

theorem Transfer.words (t : Transfer x a n p d) (cover : tri (d+1) ≤ N) (short : N < 2^d)
    (i q : ℕ) :
    ∃ z < 2^(d+q), z%2^d=x%2^d ∧ ∀ k, k%2^d=x%2^d →
      (checkAt k a d N p i q ↔ k%2^(d+q)=z) := by
  have fit : 2 ≤ N := by
    have := (tri_mono (by have := t.terms.1;omega : 2 ≤ d+1)).trans cover
    have : tri 2=3 := by decide
    omega
  obtain ⟨z,lt,rem,hit⟩ := t.lift cover short i q
  refine ⟨z,lt,rem,fun k hk => ?_⟩
  rw [← Nat.mod_eq_of_lt lt,eq_comm (a:=k%2^_),
    ← (t.move rem.symm).same_bits fit short (show Odd (1+2*i) from ⟨i,by omega⟩)
      (rem.trans hk.symm) q]
  exact ⟨fun h => h.sub hit,fun h => by simpa [checkAt] using h.add hit⟩

end Stripes.Continue
