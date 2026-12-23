import Content

namespace Window.Address
open Window.Scale Window.EvenRoot Window.Turn

-- Rows on branch b have the form b+2^a i. The common 2^t
-- and following one are stripped before retaining L more bits.
def slice (t : ℕ) (x : ℤ) := (x-2^t)/2^(t+1)
def value (m t n : ℕ) := slice t (row m n)
def takeBits (L : ℕ) (x : ℤ) : ℕ := (x % (2:ℤ)^L).toNat
def seen (m t L n : ℕ) := takeBits L (value m t n)
def branch (a b i : ℕ) := b+2^a*i

theorem below (L : ℕ) (x : ℤ) : takeBits L x<2^L := by
  have p : (0:ℤ)<2^L := by positivity
  have l := Int.emod_lt_of_pos x p
  unfold takeBits
  exact (Int.toNat_lt (Int.emod_nonneg x p.ne')).mpr (by push_cast;exact l)

theorem obs_iff {x y : ℤ} (L : ℕ) :
    takeBits L x=takeBits L y ↔ (2:ℤ)^L ∣ x-y := by
  have p : (2:ℤ)^L≠0 := by positivity
  have a := Int.emod_nonneg x p
  have b := Int.emod_nonneg y p
  rw [←Int.modEq_iff_dvd]
  unfold takeBits Int.ModEq
  omega

theorem crop {m t : ℕ} (u : Uniform m t) (n : ℕ) :
    row m n=2^t+2^(t+1)*value m t n := by
  obtain ⟨q,e⟩ := u n
  have h : value m t n=q := by
    unfold value slice
    rw [e,show (2:ℤ)^t*(2*q+1)-2^t=2^(t+1)*q by ring]
    exact Int.mul_ediv_cancel_left q (by positivity)
  rw [e,h];ring

theorem read_iff {m t : ℕ} (u : Uniform m t) (n r L : ℕ) :
    seen m t L n=seen m t L r ↔ (2:ℤ)^(t+1+L) ∣ row m n-row m r := by
  rw [seen,seen,obs_iff,crop u n,crop u r,add_sub_add_left_eq_sub,
    ←mul_sub,pow_add,Int.mul_dvd_mul_iff_left (by positivity)]

def Resolves (m a t : ℕ) :=
  ∀ b<2^a, ∀ i j L, seen m t L (branch a b i)=seen m t L (branch a b j) ↔
    i%2^L=j%2^L

theorem compare {m t n r i j : ℕ} {p z : ℤ}
    (u : Uniform m t) (op : Odd p) (oz : Odd z)
    (diff : p*(row m n-row m r)=2^(t+1)*((i:ℤ)-j)*z) (L : ℕ) :
    seen m t L n=seen m t L r ↔ i%2^L=j%2^L := by
  rw [eq_comm (a:=i%2^L)]
  change _ ↔ Nat.ModEq (2^L) j i
  rw [read_iff u,Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_ofNat]
  have h : (2:ℤ)^(t+1+L) ∣ row m n-row m r ↔
      (2:ℤ)^(t+1+L) ∣ p*(row m n-row m r) :=
    ⟨fun e => dvd_mul_of_dvd_right e _,fun e => drop_odd op (by rw [mul_comm];exact e)⟩
  rw [h,diff,pow_add,mul_assoc,Int.mul_dvd_mul_iff_left (by positivity)]
  exact ⟨drop_odd oz,fun e => dvd_mul_of_dvd_left e _⟩

end Window.Address
