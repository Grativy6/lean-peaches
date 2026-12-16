import Catch
import Growth

/-! The two original instances. In both, the existing panel comes
from binomial coefficients in that very row. -/
namespace PrimeWorkshop.Handle

def small : List ℕ := [59,27,48]
def large : List ℕ := [2283,2198,84,56]

def seven : ℕ := 37*97*101*103*107*109*113
def names : List ℕ := [29,31,47,59,67,89,97,101,239,347,349,503,647,907,911,1511,
  4513,4517,4519,4523,4547,4549,4561]

theorem read_panel (n : ℕ) (I : List ℕ) (j : ℕ) :
    reading n (Frontier.value n I) j = Growth.panel n (j::I) := by
  rw [reading,Growth.meaning,Nat.gcd_comm]
  rfl

theorem actual (n : ℕ) (I : List ℕ) : Frontier.value n I = Growth.panel n I :=
  (Growth.meaning n I).symm

theorem short : target 118 113 := by norm_num [target]
theorem long : target 4566 4561 := by norm_num [target]

set_option maxRecDepth 32000
set_option maxHeartbeats 24000000

theorem actual118 :
    Frontier.value 118 small = seven ∧
    reading 118 (Frontier.value 118 small) 5 = 1 ∧
    reading 118 (Frontier.value 118 small) 6 = 113 := by
  rw [read_panel,read_panel,actual]
  decide +kernel

theorem primes : ∀ q ∈ names, Nat.Prime q := by
  norm_num [names]

theorem actual4566 :
    Frontier.value 4566 large = names.prod ∧ names.length = 23 ∧ names.Nodup ∧
    (∀ q ∈ names, Nat.Prime q) ∧
    reading 4566 (Frontier.value 4566 large) 5 = 1 ∧
    reading 4566 (Frontier.value 4566 large) 6 = 4561 := by
  rw [read_panel,read_panel,actual]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,primes,by decide +kernel⟩

theorem first118 :
    IsLeast {i : ℕ | 0 < i ∧ i < 118 ∧ Growth.panel 118 (i::small) = 113} 6 := by
  have h : 113 ∣ Frontier.value 118 small := by rw [actual118.1];decide +kernel
  simpa only [read_panel] using first_clean short h actual118.2.1

theorem first4566 :
    IsLeast {i : ℕ | 0 < i ∧ i < 4566 ∧ Growth.panel 4566 (i::large) = 4561} 6 := by
  have h : 4561 ∣ Frontier.value 4566 large := by rw [actual4566.1];decide +kernel
  simpa only [read_panel] using first_clean long h actual4566.2.2.2.2.1

#print axioms first118
#print axioms first4566

end PrimeWorkshop.Handle
