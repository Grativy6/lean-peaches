import PowerLaw
import ShortThreshold
import PanelInputs
import StepWindow

namespace Steps
open Window.PowerGap Window.Warning
set_option maxRecDepth 16384
set_option exponentiation.threshold 16384
variable {k n c s d L : Nat}

def wide (k n : Nat) := 2^511≤n ∨ 2^279≤k
def model (k n : Nat) :=
  0<k ∧ 3*(k+1)<n ∧ k^2<58905625000000*n ∧
  (wide k n → k^2<144*n) ∧ scales k n
def stepData := ∀ k n, Earlier.Other k n → scales k n

theorem input : stepData := by
  rintro k n ⟨_,hit,no⟩ s h
  exact Window.BlockPrice.at_scale h hit no

theorem real_model (late : Earlier.Other k n) : model k n := by
  obtain ⟨p,hit,no⟩ := late
  obtain ⟨lower,coarse⟩ := Earlier.earlier p hit no
  refine ⟨p,lower,coarse,?_,input _ _ ⟨p,hit,no⟩⟩
  intro far
  apply Earlier.improved p hit no
  rcases far with low|big
  · exact low
  · have fee : (2:Nat)^558≤k^2 := by
      rw [show 558=279*2 from rfl,pow_mul]
      exact Nat.pow_le_pow_left big _
    unfold Earlier.broad at coarse
    omega

theorem small {p : Nat} (pos : 0<k) (lo : k<2^p) (t : k^2≤L*n)
    (limit : 2^p*L^512≤(2^c)^512) : Outruns k n c := by
  · unfold Outruns
    calc
      _ = k*(k^2)^512 := by rw [←pow_mul,←pow_succ']
      _ < 2^p*(k^2)^512 := Nat.mul_lt_mul_of_pos_right lo (by positivity)
      _ ≤ 2^p*(L*n)^512 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _)
      _ ≤ (2^c*n)^512 := by
        rw [mul_pow (2^c),mul_pow L,←mul_assoc]
        exact Nat.mul_le_mul_right _ limit

theorem discount (h : scales k n) (start : 2^atCost s≤k)
    (r : 84*(s+9) ≤ 512*c + 1024*s) : Outruns k n c := by
  obtain ⟨t,st,m,small⟩ := bracket start
  have pos := (Nat.two_pow_pos _).trans_le start
  have fit : k<2^(512*c+1024*t) :=
    lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by unfold atCost;omega))
  unfold Outruns
  calc
    _ = k*k^1024 := pow_succ' _ _
    _ < 2^(512*c+1024*t)*k^1024 := Nat.mul_lt_mul_of_pos_right fit (by positivity)
    _ = (2^c*(2^t*k)^2)^512 := by
      rw [mul_pow (2^c),power_id,←pow_mul, Nat.mul_comm c 512,pow_add,mul_assoc]
    _ ≤ (2^c*n)^512 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h _ m)) _

theorem high (h : scales k n) (big : 2^672≤k) : Outruns k n 2 :=
  discount h (s:=0) big (by decide)
theorem higher (h : scales k n) (big : 2^756≤k) : Outruns k n 0 :=
  discount h (s:=1) big (by decide)
theorem mid (h : model k n) (large : wide k n) : Outruns k n 9 := by
  by_cases big : 2^672≤k
  · exact (high h.2.2.2.2 big).weaker (by decide)
  exact small h.1 (lt_of_not_ge big) (h.2.2.2.1 large).le (by decide +kernel)
theorem any (h : model k n) : Outruns k n 47 := by
  by_cases big : 2^279≤k
  · exact (mid h (Or.inr big)).weaker (by decide)
  exact small h.1 (lt_of_not_ge big) h.2.2.1.le (by decide +kernel)

theorem starts (h : model k n) (cert : report k) : passes k n 17 :=
  (seventeen k).mpr cert n h.2.2.2.2

end Steps
