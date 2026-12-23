import Plateau

/- For exact evidence at a *single* precision, an unresolved slope
   can still settle a constant branch. Keep this result separate from
   a certificate that will work at every precision. -/
namespace Window.Census
open Window.K Window.Warning Window.Cover Window.Samples Finset

def tally (k m b y : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,r => if (along r k).2%2^b = y%2^b then 1 else 0
  | f+1,a,r =>
    match check k m a r b y with
    | some c => c
    | none =>
      if b ≤ 2*a+2 ∧ ((along (r+stride m a) k).2-(along r k).2)%2^b = 0
      then if (along r k).2%2^b = y%2^b then 2^(f+1) else 0
      else tally k m b y f (a+1) r + tally k m b y f (a+1) (r+stride m a)

theorem identical {k m b a r : ℕ} (hi : k < 2*2^m)
    (limit : b ≤ 2*a+2) (zero : 2^b ∣ slope k r (stride m a)) (t : ℕ) :
    ways (r+stride m a*t) k ≡ ways r k [MOD 2^b] := by
  have q := (Nat.modEq_zero_iff_dvd.mpr zero).mul_left t
  rw [Nat.mul_zero] at q
  have p := q.add_left (ways r k)
  rw [Nat.add_zero] at p
  exact ((two_readings m a k r t hi).of_dvd (Nat.pow_dvd_pow _ limit)).symm.trans p

theorem tally_exact (k m b y f a r : ℕ) (hi : k < 2*2^m)
    (ends : a+f=b) : tally k m b y f a r = count k m a r b y := by
  induction f generalizing a r with
  | zero =>
    have h : a=b := by omega
    rw [h,tally,count,Nat.sub_self,pow_zero,sum_range_one]
    simp [yes,along_exact]
  | succ f ih =>
    rw [tally]
    split
    · rename_i c e
      rw [check] at e
      exact (closed hi e _ _ le_rfl (Nat.ModEq.refl _)).symm
    split
    · rename_i good
      simp only [along_exact] at good ⊢
      have eq (t : ℕ) : yes k b y (r+stride m a*t) = yes k b y r := by
        unfold yes
        rw [show ways (r+stride m a*t) k%2^b=ways r k%2^b from
          identical hi good.1 (Nat.dvd_of_mod_eq_zero good.2) t]
      unfold count
      simp_rw [eq]
      rw [sum_const,card_range,show b-a=f+1 by omega,smul_eq_mul,yes]
      split <;> simp
    · rw [divide k m a _ _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega)]

def finiteSum (k b y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => finiteSum k b y i + tally k k.log2 b y b 0 i

def now (k b y : ℕ) := finiteSum k b y (2^k.log2)

theorem now_exact (k b y : ℕ) : now k b y = (rows k b y).card := by
  have hi : k < 2*2^k.log2 := by
    have h := Nat.lt_log2_self (n:=k)
    rwa [Nat.pow_succ'] at h
  have aux (i : ℕ) : finiteSum k b y i =
      ∑ r ∈ range i, count k k.log2 0 r b y := by
    induction i with
    | zero => simp [finiteSum]
    | succ i ih =>
      rw [finiteSum,sum_range_succ,ih,tally_exact _ _ _ _ _ _ _ hi (by omega)]
  rw [now,aux,census]

end Window.Census
