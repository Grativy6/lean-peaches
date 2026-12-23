import Ends
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Growing Window.Meters
variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}

set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def picked : ℕ := 71270956347639663183344833735945298490015588005028887247722737190794347750096912
def countAt (n : ℕ) := (along n 16).2

theorem countAt_eq (n : ℕ) : countAt n = ways n 16 := by rw [countAt,along_exact]

theorem first_sixteen :
    (primes 82 16).card=16 ∧ (primes 83 16).card=17 ∧
    bank 82 16=107147677900122307955347471 ∧ charge 16 (bank 82 16)=96 := by
  decide +kernel

theorem same_primes : Fits 82 16 picked 4200 := by
  rw [combined,←countAt_eq]
  decide +kernel

theorem all_splits : Imitates 82 16 4200 166 :=
  (quiet_iff (by decide) (by rw [first_sixteen.2.2.2])).mpr (row_exists same_primes)

theorem count_length : 2^4200<ways picked 16 ∧ (ways picked 16).log2=4200 ∧
    ways picked 16/2^4110=2^90 ∧ ways picked 16/2^4109=2^91+1 ∧
    ways picked 16%2^84=0 ∧ ways picked 16%2^85=2^84 := by
  rw [←countAt_eq]
  decide +kernel

theorem fooled : Echo 16 (2^83) 83 picked 4200 := by
  have lt := count_length.1
  have le := count_length.2.1
  have off : ¬Extra picked 16 := by
    intro paid
    obtain ⟨_,v,h⟩ := (power_iff ..).mp paid
    rw [h,Nat.log2_two_pow] at le
    exact lt.ne (by rw [h,le])
  refine ⟨by decide,by decide,lt,le,?_,?_,off⟩ <;> rw [←countAt_eq] <;> decide +kernel

def face (v d : ℕ) :=
  v/2^(4200-(166-d)) = 2^(166-d) ∧ v%2^d=0

theorem fixed_row :
    ∀ d∈List.range 167, face (ways picked 16) d ↔ 76≤d ∧ d≤84 := by
  rw [←countAt_eq]
  unfold face
  decide +kernel

theorem thirty : 2^4200%83=30 ∧ ways picked 16%83=49 ∧
    ∀ i∈List.range 83, countAt i%83≠30 := by
  rw [←countAt_eq]
  decide +kernel

theorem impossible (n : ℕ) : ways n 16%83≠2^4200%83 := by
  have p := Window.Inside.row_digit (by decide : Nat.Prime 83)
    (Nat.mod_modEq n 83) (by decide : 16<83)
  have e := thirty.2.2 (n%83) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rwa [countAt_eq,show ways (n%83) 16%83=ways n 16%83 from p,←thirty.1] at e

theorem at4200 : feasible Q 16 4200 ↔ Q<83 := by
  constructor
  · intro yes
    by_contra! b
    obtain ⟨n,p⟩ := yes (by decide : Nat.Prime 83) (by decide) b
    exact impossible n p
  intro lt
  exact row_exists (fits_mono same_primes (by omega))

theorem actual_4200 (n : ℕ) : (∑ i∈range 17,n.choose i)≠2^4200 := by
  intro h
  exact impossible n (congrArg (·%83) ((Window.Center.standard_count n 16).trans h))

theorem price4200 : Imitates Q 16 4200 166 ↔ Q<83 := by
  constructor
  · intro h
    obtain ⟨n,pass,_⟩ := h 83 83 (by decide)
    exact at4200.mp (row_exists pass)
  intro h L d le
  obtain ⟨n,pass,echo⟩ := all_splits _ _ le
  exact ⟨n,fits_mono pass (by omega),echo⟩

end Window.Prefix
