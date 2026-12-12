import clients.HalfReturn
import clients.SquareGrid

/-! A one-bit matrix. Each entry is the parity of the quotient,
so no matrix entry ever exceeds one. All coefficients are local
Möbius values and all products in the test are integers. -/
namespace CleanPeaches.BinaryMatrix
open Finset ArithmeticFunction SquareReading MeanTest HalfReturn

def entry (i j n : ℕ) : ℕ := n/(i*j)%2

def read (H n : ℕ) : ℤ :=
  ∑ i ∈ Ioc 0 H, ∑ j ∈ Ioc 0 H, moebius i * moebius j * entry i j n

theorem bit (i j n : ℕ) : entry i j n = 0 ∨ entry i j n = 1 := by unfold entry;omega

theorem original (i j n : ℕ) :
    (entry i j n:ℤ) = (↑(n/(i*j):ℕ):ℤ) - 2*↑(n/2/(i*j):ℕ) := by
  have eq := OddQuotients.odd_bit (i*j) n
  unfold OddQuotients.oddBit at eq
  apply Int.cast_injective (α:=ℚ)
  simpa only [entry,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using eq.symm

theorem two (H n : ℕ) : read H n = square H n - 2*square H (n/2) := by
  unfold read square form
  simp only [original,mul_sub,mul_left_comm (moebius _ * moebius _) (2:ℤ),
    sum_sub_distrib,←mul_sum]

theorem returned {H n : ℕ} (short : n < (H+1)^2) :
    delta n = read H n + 4*walk (min H (n/2)) - 2*walk (min H n) := by
  rw [delta,two]
  linear_combination 2 * signed ((Nat.div_le_self n 2).trans_lt short) - signed short

theorem centered {H n : ℕ} (short : n < (H+1)^2) (large : 2*H ≤ n) :
    read H n = delta n - 2*walk H := by
  rw [returned short,min_eq_left (by omega : H ≤ n/2),min_eq_left (by omega : H ≤ n)]
  ring

def charge (v : ℤ) (H n : ℕ) := (v * read H n).toNat

def bill (v : ℤ) (H : ℕ) := ∑ i ∈ range H, charge v H ((i+1)*H)

def cost (H : ℕ) := min (bill 1 H) (bill (-1) H)

theorem distance {H i n : ℕ} (h₀ : i*H ≤ n) (h₁ : n ≤ (i+1)*H) :
    |delta n - delta ((i+1)*H)| ≤ 3*(H:ℤ) := by
  have u := abs_le.mp (SquareGrid.move h₁)
  have v := abs_le.mp (SquareGrid.move (show n/2 ≤ (i+1)*H/2 from Nat.div_le_div_right h₁))
  rw [Nat.succ_mul] at h₁ u v ⊢
  rw [abs_le,delta,delta]
  constructor <;> omega

theorem sampled {H i n : ℕ} (inside : i < H) (h₀ : i*H ≤ n) (h₁ : n ≤ (i+1)*H)
    {v : ℤ} (unit : |v| = 1) :
    (v * delta n).toNat ≤ 9*H + charge v H ((i+1)*H) := by
  let t := (i+1)*H
  have short : t < (H+1)^2 := lt_of_le_of_lt (Nat.mul_le_mul_right H inside)
    (by nlinarith)
  have cap (d : ℕ) : |walk (min H d)| ≤ (H:ℤ) :=
    (SquareGrid.walk_le _).trans (by exact_mod_cast min_le_left H d)
  have h : |delta n - read H t| ≤ 9*(H:ℤ) := by
    have r : |delta n - delta t| ≤ 3*(H:ℤ) := distance h₀ h₁
    rw [abs_le] at r ⊢
    obtain ⟨a,b⟩ := abs_le.mp (cap (t/2))
    obtain ⟨c,d⟩ := abs_le.mp (cap t)
    rw [returned short] at r
    constructor <;> linarith only [r.1,r.2,a,b,c,d]
  have k := le_abs_self (v * (delta n - read H t))
  rw [abs_mul,unit,one_mul,mul_sub] at k
  have lo : v * read H t ≤ (charge v H t:ℤ) := Int.toNat_le.mp le_rfl
  change (v * delta n).toNat ≤ 9*H + charge v H t
  rw [Int.toNat_le,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [k,h,lo]

end CleanPeaches.BinaryMatrix
