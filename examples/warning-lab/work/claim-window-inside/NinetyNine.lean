import TopThird
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

theorem together {q u : ℕ} (hp : p.Prime) (op : p%2=1)
    (hq : q.Prime) (oq : q%2=1) (ne : p≠q) (pa : 0<a) (pu : 0<u)
    (eq : n+1=p^a*q^u*t) (odd : k%2=1)
    (lo : p^a≤k) (hi : k<3*p^a) (low : q^u≤k) (high : k<3*q^u) :
    ways n k ≡ (p^a+q^u)*t [MOD p*q] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr ne)).mp
  rw [add_mul]
  have a0 := Nat.modEq_zero_iff_dvd.mpr
    ((dvd_pow_self p pa.ne').trans (dvd_mul_right _ t))
  have u0 := Nat.modEq_zero_iff_dvd.mpr
    ((dvd_pow_self q pu.ne').trans (dvd_mul_right _ t))
  constructor
  · apply (one_odd hp op (h:=q^u*t) (by rw [eq,mul_assoc]) odd lo hi).trans
    simpa using (a0.add_right (q^u*t)).symm
  apply (one_odd hq oq (h:=p^a*t) (by rw [eq,mul_comm (p^a),mul_assoc]) odd low high).trans
  exact (u0.add_left (p^a*t)).symm

def row (k : ℕ) := 11≤k ∧ k<27 ∧ k%2=1

theorem joint33 (lim : row k) (e : n+1=99*t) :
    ways n k ≡ 20*t [MOD 33] := by
  obtain ⟨ge,lt,odd⟩ := lim
  exact together (a:=2) (p:=3) (u:=1) (q:=11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) e odd
    (by omega) lt ge (by omega)

theorem clock (b : ℕ) : 2^b ≡ 2^(b%10) [MOD 33] := by
  have t : 2^10 ≡ 1 [MOD 33] := by decide
  conv_lhs => rw [←Nat.mod_add_div b 10,pow_add,pow_mul]
  simpa using (t.pow (b/10)).mul_left (2^(b%10))

theorem clock_iff (lim : row k) (e : n+1=99*t) (b : ℕ) :
    ways n k ≡ 2^b [MOD 33] ↔ t ≡ 5*2^(b%10) [MOD 33] := by
  have almost : 5*(20*t) ≡ t [MOD 33] := by
    rw [←mul_assoc]
    exact (by decide : 5*20 ≡ 1 [MOD 33]).mul_right t |>.trans (by rw [one_mul])
  have back : 20*(5*2^(b%10)) ≡ 2^(b%10) [MOD 33] := by
    rw [←mul_assoc]
    simpa using (show 100 ≡ 1 [MOD 33] by decide).mul_right (2^(b%10))
  constructor
  · intro h
    exact almost.symm.trans (((joint33 lim e).symm.trans (h.trans (clock b))).mul_left 5)
  intro h
  exact (joint33 lim e).trans ((h.mul_left 20).trans (back.trans (clock b).symm))

theorem passes (lim : row k) (e : n+1=99*t) :
    (∃ b : ℕ, ways n k ≡ 2^b [MOD 33]) ↔
      t%33 ∈ ([5,10,20,7,14,28,23,13,26,19] : List ℕ) := by
  have table : ∀ i : Fin 33, (∃ b : Fin 10, i.val=(5*2^b.val)%33) ↔
      i.val∈([5,10,20,7,14,28,23,13,26,19] : List ℕ) := by decide +kernel
  rw [←show (∃ b : Fin 10, t%33=(5*2^b.val)%33) ↔ _ from table ⟨t%33,Nat.mod_lt _ (by decide)⟩]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨⟨b%10,Nat.mod_lt _ (by decide)⟩,(clock_iff lim e b).mp h⟩
  rintro ⟨b,h⟩
  exact ⟨b.val,(clock_iff lim e _).mpr (by rw [Nat.mod_eq_of_lt b.isLt];exact h)⟩

theorem mismatch (lim : row k) (e : n+1=99*t) (same : t%33=1) :
    ways n k ≡ 2^1 [MOD 3] ∧ ways n k ≡ 2^6 [MOD 11] ∧
    ¬(∃ b : ℕ, ways n k ≡ 2^b [MOD 33]) ∧ ¬Extra n k := by
  have eq : ways n k ≡ 20 [MOD 33] := by
    have u : t≡1 [MOD 33] := same
    exact (joint33 lim e).trans (by simpa using u.mul_left 20)
  have no : ¬(∃ b : ℕ, ways n k ≡ 2^b [MOD 33]) := by
    rw [passes lim e,same]
    decide
  refine ⟨(eq.of_dvd (by decide : 3∣33)).trans (by decide),
    (eq.of_dvd (by decide : 11∣33)).trans (by decide),no,?_⟩
  intro hit
  obtain ⟨_,b,h⟩ := (power_iff ..).mp hit
  exact no ⟨b, by rw [h]⟩

end Window.Inside
