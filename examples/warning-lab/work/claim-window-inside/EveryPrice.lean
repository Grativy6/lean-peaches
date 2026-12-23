import ChosenDigits
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

/-- A name for the exact set of successful multipliers at one row. -/
def Price (n k d : ℕ) := ∀ c : ℕ, Accepts (n+1) k c ↔ d∣c

theorem visible (hd : d∣fee k) (f : ∀ p∈(fee k).primeFactors, Shows N k d p) :
    (fee k).gcd N=d ∧ d.Coprime (count N k) := by
  have nd := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd (fee_pos k))
  constructor
  · refine Nat.gcd_eq_iff.mpr ⟨hd,?_,?_⟩
    · apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
      intro p a hp ha
      by_cases z : a=0
      · simp [z]
      have pf := (dvd_pow_self p z).trans (ha.trans hd)
      exact Nat.pow_dvd_of_le_of_pow_dvd ((hp.pow_dvd_iff_le_factorization nd).mp ha)
        (f _ (Nat.mem_primeFactors.mpr ⟨hp,pf,(fee_pos k).ne'⟩)).1
    intro c cD cN
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p a hp ha
    apply (hp.pow_dvd_iff_le_factorization nd).mpr
    by_contra! large
    have pf := (dvd_pow_self p (by omega : a≠0)).trans (ha.trans cD)
    exact (f _ (Nat.mem_primeFactors.mpr ⟨hp,pf,(fee_pos k).ne'⟩)).2.1
      (Nat.pow_dvd_of_le_of_pow_dvd large (ha.trans cN))
  apply Nat.coprime_of_dvd
  intro p hp pd dv
  have mem := Nat.mem_primeFactors.mpr ⟨hp,pd.trans hd,(fee_pos k).ne'⟩
  exact hp.not_dvd_one (((f p mem).2.2 pd).dvd_iff (dvd_refl _)|>.mp dv)

theorem per_row (n k : ℕ) : Accepts (n+1) k ((fee k).gcd (n+1)) := by
  rw [Accepts,←Nat.gcd_mul_right]
  exact Nat.dvd_gcd (accepts (dvd_refl _)) (dvd_mul_right _ _)

theorem certificate (g : (fee k).gcd (n+1)=d) (unit : d.Coprime (count (n+1) k)) :
    Price n k d := by
  intro c
  constructor
  · intro ok
    exact unit.dvd_of_dvd_mul_right ((show d∣n+1 by rw [←g];exact Nat.gcd_dvd_right ..).trans ok)
  intro dv
  have a := per_row n k
  rw [g] at a
  exact dvd_trans a (Nat.mul_dvd_mul dv (dvd_refl _))

theorem repeats_iff (k d : ℕ) :
    (∃ z, ∀ n, n+1 ≡ z [MOD window k] → Price n k d) ↔ d∣fee k := by
  constructor
  · rintro ⟨z,f⟩
    have plus : z+window k - 1 + 1 = z+window k :=
      Nat.sub_add_cancel (by have := positive_window k;omega)
    have h := f (z+window k-1) (by rw [plus];exact Nat.add_mod_right _ _)
    exact (h _).mp (accepts (dvd_refl _))
  intro dv
  obtain ⟨z,F⟩ := at_every_prime dv
  refine ⟨z,fun n e => ?_⟩
  have v := visible dv (F _ e)
  exact certificate v.1 v.2

theorem within (z start k : ℕ) :
    ∃ n, start≤n ∧ n<start+window k ∧ n+1 ≡ z [MOD window k] := by
  let W := window k
  let u := (start+1)%W
  have pos : 0<W := positive_window _
  have lt : u<W := Nat.mod_lt _ pos
  let m := (z+W-u)%W
  have hm : m<W := Nat.mod_lt _ pos
  refine ⟨start+m,by omega,by change start+m<start+W;omega,?_⟩
  have e : m ≡ z+W-u [MOD W] := Nat.mod_modEq ..
  have h : start+1 ≡ u [MOD W] := (Nat.mod_modEq ..).symm
  rw [Nat.add_right_comm]
  apply (h.add e).trans
  rw [show u+(z+W-u)=z+W by omega]
  exact Nat.add_mod_right _ _

theorem all_prices (k d start : ℕ) :
    (∃ n, start≤n ∧ n<start+window k ∧ Price n k d) ↔ d∣fee k := by
  constructor
  · rintro ⟨n,_,_,p⟩
    exact (p _).mp (accepts (dvd_refl _))
  intro dv
  obtain ⟨z,F⟩ := (repeats_iff k d).mpr dv
  obtain ⟨n,le,lt,e⟩ := within z start k
  exact ⟨n,le,lt,F _ e⟩

theorem any_row (k d : ℕ) :
    (∃ n, Price n k d) ↔ d∣fee k := by
  exact ⟨fun ⟨_,p⟩ => (p _).mp (accepts (dvd_refl _)),fun dv =>
    let ⟨n,_,_,p⟩ := (all_prices k d 0).mpr dv
    ⟨n,p⟩⟩

theorem fixed_tail (start k c : ℕ) :
    (∀ n≥start, Accepts (n+1) k c) ↔ fee k∣c := by
  obtain ⟨n,le,_,p⟩ := (all_prices k (fee k) start).mpr (dvd_refl _)
  exact ⟨fun h => (p c).mp (h _ le),fun dv _ _ => accepts dv⟩

end Window.Inside
