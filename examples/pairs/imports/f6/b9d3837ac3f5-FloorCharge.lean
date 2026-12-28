import TenSwaps
import TwelveSwaps
import Reach14

/- The cost at each individual seed matters. In particular, the
   common modulus alone admits a spurious first candidate at 14. -/
namespace Scales
open Window.K Window.Warning

def Gate (k c d : ℕ) := ∀ n : ℕ, 2*k+1<n → 2^d ∣ ways n k → 2^c ≤ ways n k
def Floor (k d b : ℕ) := ∀ n : ℕ, 2*k+1<n → 2^d ∣ ways n k → b ≤ n
def Crossing (k d b h : ℕ) :=
  Floor k d b ∧ 2*k+1<b ∧ 2^d ∣ ways b k ∧ ∀ t : ℕ, Gate k t d ↔ t ≤ h

theorem count_at {k b d h : ℕ} (A : ℤ) (pos : 0<A) (f : ℤ → ℤ)
    (spec : ∀ n : ℕ, A*(ways n k : ℤ)=f n)
    (ok : A*(2:ℤ)^d ∣ f b ∧ A*2^h ≤ f b ∧ f b < A*2^(h+1)) :
    2^d ∣ ways b k ∧ 2^h ≤ ways b k ∧ ways b k < 2^(h+1) := by
  rw [←spec] at ok
  rw [mul_dvd_mul_iff_left pos.ne',mul_le_mul_iff_right₀ pos,mul_lt_mul_iff_right₀ pos] at ok
  exact_mod_cast ok

theorem cross {k d b h : ℕ} (pos : 0<k) (start : Floor k d b) (late : 2*k+1<b)
    (good : 2^d ∣ ways b k ∧ 2^h ≤ ways b k ∧ ways b k < 2^(h+1)) : Crossing k d b h := by
  obtain ⟨paid,lo,hi⟩ := good
  refine ⟨start,late,paid,fun t => ⟨?_,?_⟩⟩
  · intro hit
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((hit b late paid).trans_lt hi))
  · intro low n live test
    have mono : Monotone (fun i => ways i k) :=
      monotone_nat_of_le_succ fun i => (grows i k pos).le
    exact (Nat.pow_le_pow_right (by decide) low).trans (lo.trans (mono (start n live test)))

theorem price {k d b h t n : ℕ} (first : Crossing k (d+1) b h) (ok : t≤h)
    (late : 2*k+1<n) (bound : 2^d ∣ ways n k ∧ ways n k < 2^t)
    (i : ℕ) : Gate k t i ↔ d+1≤ i := by
  constructor
  · intro rule
    by_contra! low
    exact bound.2.not_ge (rule n late (dvd_trans (Nat.pow_dvd_pow 2 (by omega : i≤d)) bound.1))
  · intro le y above full
    exact (first.2.2.2 t).mpr ok y above (dvd_trans (Nat.pow_dvd_pow _ le) full)

theorem scale {k n w d : ℕ} {A : ℤ} {f : ℤ → ℤ}
    (spec : ∀ n : ℕ, A*(ways n k : ℤ)=f n)
    (factor : (2:ℤ)^w ∣ A) (paid : 2^d ∣ ways n k) : (2:ℤ)^(d+w) ∣ f n := by
  rw [←spec,add_comm,pow_add]
  exact mul_dvd_mul factor (by exact_mod_cast paid)

theorem restore {n z q : ℤ} {c w m : ℕ} (early : c+1 ≤ m) (room : c ≤ w)
    (value : (2:ℤ)^w ∣ (n-z)*q)
    (digit : (q%(2^m))%(2^(c+1)) = 2^c) :
    n ≡ z [ZMOD (2:ℤ)^(w-c)] := by
  rw [Int.emod_emod_of_dvd q (pow_dvd_pow 2 early)] at digit
  have split := Int.emod_add_mul_ediv q (2^(c+1))
  rw [digit] at split
  let v := 1+2*(q/(2^(c+1)))
  have eq : q = v*2^c := by
    unfold v
    calc
      q = 2^c + 2^(c+1)*(q/2^(c+1)) := split.symm
      _ = _ := by rw [pow_succ (2:ℤ) c];ring
  have odd : ¬2 ∣ v := by unfold v;omega
  have cop := Int.prime_two.coprime_iff_not_dvd.mpr odd
  rw [eq,←mul_assoc,←Nat.sub_add_cancel room,pow_add] at value
  have close := (mul_dvd_mul_iff_right (by positivity : (2:ℤ)^c≠0)).mp value
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr (cop.pow_left.dvd_of_dvd_mul_right close))

theorem lower {n z a m : ℤ} {b : ℕ} (start : a≤n) (pos : 0<m)
    (near : n ≡ z [ZMOD m]) (small : (b:ℤ)≤a+(z-a)%m) : (b:ℤ)≤n := by
  have eq : (n-a)%m=(z-a)%m := near.sub_right a
  have rem := Int.emod_add_mul_ediv (n-a) m
  have prod := mul_nonneg pos.le (Int.ediv_nonneg (sub_nonneg.mpr start) pos.le)
  omega

theorem floor_of {I : Type} {k b d w m : ℕ} {n : ℕ}
    (f der : ℤ → ℤ) (q : ℤ → ℤ → ℤ) (roots : I → ℤ) (loss : I → ℕ)
    (diff : ∀ n z, (n-z)*q n z=f n-f z)
    (tan : ∀ n z, n%(2^m)=z%(2^m) → q n z%(2^m) = der z%(2^m))
    (near : ∃ i, (n:ℤ) ≡ roots i [ZMOD (2:ℤ)^m])
    (fine : ∀ i, let z := roots i; let c := loss i
       c+1≤m ∧ c≤d+w ∧ (2:ℤ)^(d+w) ∣ f z ∧
       (der z%(2^m))%(2^(c+1))=2^c ∧
       (b:ℤ)≤(2*k+2:ℕ)+ (z-(2*k+2:ℕ))%2^(d+w-c))
    (late : 2*k+1<n) (paid : (2:ℤ)^(d+w) ∣ f n) : b≤n := by
  obtain ⟨i,hi⟩ := near
  obtain ⟨low,room,yes,digit,cost⟩ := fine i
  have dv : (2:ℤ)^(d+w) ∣ ((n:ℤ)-roots i)*q n (roots i) := by
    rw [diff]
    exact dvd_sub paid yes
  rw [←tan _ _ hi] at digit
  have hit := restore low room dv digit
  exact_mod_cast lower (by omega : ((2*k+2:ℕ):ℤ) ≤ (n:ℤ)) (by positivity) hit cost

end Scales
