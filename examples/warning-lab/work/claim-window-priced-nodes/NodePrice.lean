import All137
import PairCover
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

/-- Shared low digits, summed over all other nodes. -/
def rent (s : Finset ℕ) (i : ℕ) := ∑ j ∈ s.erase i, common i j

/-- First prefix that distinguishes i. The singleton needs zero digits. -/
def radius (s : Finset ℕ) (i : ℕ) := (s.erase i).sup fun j => common i j+1

def Passes (F : R[X]) (B n : ℕ) := (2:R)^B∣F.eval (n:R)

def Exact (a : R) (b : ℕ) := (2:R)^b∣a ∧ a∣(2:R)^b

variable {s : Finset ℕ} {i j x y b d : ℕ} {a z : R} {F : R[X]}

theorem Exact.mul {e : ℕ} (p : Exact a b) (q : Exact z e) : Exact (a*z) (b+e) := by
  rw [Exact,pow_add]
  exact ⟨mul_dvd_mul p.1 q.1,mul_dvd_mul p.2 q.2⟩

theorem Exact.iff_dvd (p : Exact a b) (e : ℕ) : (2:R)^e∣a ↔ e≤b := by
  refine ⟨fun h => ?_,fun h => dvd_trans (pow_dvd_pow _ h) p.1⟩
  have h' := dvd_trans h p.2
  have u : (2:R)^e ∣ (((2:ℕ)^b:ℕ):R) := by push_cast;exact h'
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp ((cast_dvd _ _).mp u)

theorem Exact.nonzero (p : Exact a b) : a≠0 := by
  intro eq
  have h := p.2
  rw [eq,zero_dvd_iff] at h
  exact pow_ne_zero _ two_ne h

theorem pair_exact (ne : i≠j) : Exact ((i:R)-j) (common i j) := common_price ne

theorem rent_exact (s : Finset ℕ) (i : ℕ) : Exact (differences s i) (rent s i) := by
  rw [Exact,differences,rent,←prod_pow_eq_pow_sum]
  exact ⟨prod_dvd_prod_of_dvd _ _ (fun _ h => (common_price (mem_erase.mp h).1.symm).1),
    prod_dvd_prod_of_dvd _ _ (fun _ h => (common_price (mem_erase.mp h).1.symm).2)⟩

theorem pair_iff (ne : i≠j) (b : ℕ) : i≡j [MOD 2^b] ↔ b≤common i j := by
  rw [←cast_same,(pair_exact ne).iff_dvd]

theorem common_symm (i j : ℕ) : common i j=common j i := by
  rw [common,common,apart,apart,add_comm]

theorem radius_iff : radius s i ≤ d ↔ ∀ j∈s.erase i, ¬i≡j [MOD 2^d] := by
  rw [radius,Finset.sup_le_iff]
  exact forall_congr' fun j => forall_congr' fun h => by
    rw [pair_iff (mem_erase.mp h).1.symm];omega

theorem reach (h : radius s i≤d) (hj : j∈s.erase i) : common i j + 1 ≤ d :=
  (Finset.le_sup (f:=fun j => common i j+1) hj).trans h

theorem reaches (h : radius s i≤d) (hj : j∈s.erase i)
    (x : R) (paid : (2:R)^d∣x) : 2*((i:R)-j)∣x := by
  apply dvd_trans _ paid
  apply dvd_trans _ (pow_dvd_pow _ (reach h hj))
  rw [pow_succ']
  exact mul_dvd_mul_left _ (common_price (mem_erase.mp hj).1.symm).2

theorem no_shared (hi : i∈s) (hj : j∈s) (di : radius s i≤d) (dj : radius s j≤b)
    (a : x≡i [MOD 2^d]) (c : x≡j [MOD 2^b]) : i=j := by
  by_contra ne
  rcases le_total d b with h|h
  · exact radius_iff.mp di j (mem_erase.mpr ⟨Ne.symm ne,hj⟩)
      (a.symm.trans (c.of_dvd (Nat.pow_dvd_pow _ h)))
  exact radius_iff.mp dj i (mem_erase.mpr ⟨ne,hi⟩)
    (c.symm.trans (a.of_dvd (Nat.pow_dvd_pow _ h)))

end Window.Addresses
