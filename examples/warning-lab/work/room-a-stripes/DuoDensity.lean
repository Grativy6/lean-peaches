import DuoCompact
import DuoReturn
import BlockGate

noncomputable section
namespace Stripes.Duo
open Slide Finset Reentry Reflection
open scoped Classical

variable {s t a n x e f : ℕ} {S : Finset ℕ}

theorem required (cap : t ≤ 38) (full : fullBlock s) : s%2^width t ∈ pool t := by
  have gate := Longest.first_gate full
  rw [pool_iff cap]
  refine ⟨gate,?_,?_⟩
  · intro lost
    have paid := missing (Or.inr (by omega)) lost
    rw [full 31 (by decide)] at paid
    omega
  intro lost
  have paid := missing (Or.inl (by omega)) lost
  rw [full 12 (by decide)] at paid
  omega

theorem eligible (full : fullBlock s) : s%2^83 ∈ retained := by
  refine mem_sdiff.mpr ⟨required (t:=38) (by decide) full,?_⟩
  intro late
  have paid := (late_failure late).2
  rw [full 31 (by decide)] at paid
  omega

theorem extension_drift (fit : x < 2^e) (lo : e ≤ f) : drift (extensions f e x) f 1 := by
  have single : drift {x} e 1 := by
    simpa using basic_drift (S:={x}) (e:=e) (by simpa)
  have same : extensions f e x=widen {x} e f := by
    ext i;simp [extensions,widen,RunMass.before]
  rw [same]
  exact widen_drift (by simpa) lo single

theorem late_drift : drift lateWords 83 2 := by
  have sub : extensions 83 77 (evenX-31) ⊆ extensions 83 74 (evenX-31) := by
    intro i hi
    obtain ⟨low,eq⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨low,?_⟩
    rw [← Nat.mod_mod_of_dvd i (pow_dvd_pow 2 (by decide : 74 ≤ 77)),eq];decide
  have base := extension_drift (x:=evenX-31) (e:=74) (f:=83) (by decide) (by decide)
  have tail := extension_drift (x:=evenX-31) (e:=77) (f:=83) (by decide) (by decide)
  unfold lateWords seven
  rw [show 74+3=77 by rfl]
  have both := drift_remove base tail sub
  rw [show 1+1=2 by rfl] at both
  exact both

theorem error_bound : drift retained 83 76 := by
  have rule := pool_drift (by decide : 3 ≤ 38) (by decide)
  rw [show width 38=83 by rfl] at rule
  have sub : lateWords ⊆ pool 38 := late_clear.trans (clear_subset _)
  unfold retained
  have both := drift_remove rule late_drift sub
  rw [show 2*(38-3)+4+2=76 by rfl] at both
  exact both

def startsIn (a n : ℕ) := (range n).filter fun j => fullBlock (a+j)

theorem subgrid (a n : ℕ) : startsIn a n ⊆ seen retained 83 a n :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,eligible (mem_filter.mp h).2⟩

theorem exact_period (a k : ℕ) :
    (seen retained 83 a (2^83*k)).card=limitCount*k := by
  have low : ∀ u ∈ retained, u < 2^83 :=
    fun _ mem => pool_small (mem_sdiff.mp mem).1
  obtain ⟨T,good,qty,eq⟩ := rotate low a (2^83*k)
  rw [eq,RunMass.period good,qty,precise_counts.2.2,mul_comm]

theorem integer_bound (a n : ℕ) :
    2^83*(startsIn a n).card ≤ limitCount*n+76*2^83 := by
  have raw := (abs_sub_le_iff.mp (error_bound a n)).1
  rw [precise_counts.2.2] at raw
  have access : ((startsIn a n).card:ℝ) ≤ (seen retained 83 a n).card :=
    by exact_mod_cast card_le_card (subgrid a n)
  have div : ((startsIn a n).card:ℝ)-76 ≤ limitCount*n/(2:ℝ)^83 := by
    rw [mul_comm (limitCount:ℝ),mul_div_assoc]
    linarith
  have mult := (le_div_iff₀ (by norm_num : (0:ℝ)<2^83)).mp div
  rw [sub_mul,sub_le_iff_le_add,mul_comm _ ((2:ℝ)^83)] at mult
  exact_mod_cast mult

theorem margin : 6144*limitCount+2736128=2^83 := by decide

/-- Every interval of this length or longer has fewer than one
    successful start per 6144 positions, including incomplete periods. -/
theorem strict_interval (a : ℕ) (large : 1650509502228355999000049 ≤ n) :
    6144*(startsIn a n).card < n := by
  have cap := integer_bound a n
  unfold limitCount at cap
  omega

end Stripes.Duo
