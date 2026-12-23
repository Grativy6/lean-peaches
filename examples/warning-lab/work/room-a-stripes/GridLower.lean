import ShareGrid

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

def losingBelow (X : ℕ) := (range X).filter (fun k => (places k).card+2 ≤ k)
def inGrid (S : Finset ℕ) (X : ℕ) := RunMass.before X 83 S

variable {S : Finset ℕ}

theorem Grid.inside (g : Grid S) (X : ℕ) : inGrid S X ⊆ losingBelow X := by
  intro k mem
  obtain ⟨low,row⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨low,g.missing _ row⟩

theorem Grid.period (g : Grid S) (m : ℕ) :
    (inGrid S (modulus*m)).card=m*assured := by
  rw [inGrid,modulus,RunMass.period (e:=83) g.small,g.amount]

/-- The last incomplete period can be dropped. No assumption on
    the limiting density of all losing inputs appears here. -/
theorem full_periods (X : ℕ) :
    X/2^83*598566371486443418719064 ≤ (losingBelow X).card := by
  obtain ⟨S,g⟩ := grid
  have low : modulus*(X/modulus) ≤ X := by rw [mul_comm];exact Nat.div_mul_le_self _ _
  have inclusion : (inGrid S (modulus*(X/modulus))).card ≤ (inGrid S X).card :=
    RunMass.more_words low
  rw [← show (inGrid S (modulus*(X/modulus))).card=X/2^83*598566371486443418719064 from
    g.period _]
  exact inclusion.trans (card_le_card (g.inside X))

theorem finite_fraction :
    61890312227474923184*2^83 < 10^21*assured ∧ 10^21*assured < 61890312227474923185*2^83 :=
  by decide

/-- Explicit finite threshold for the strict decimal lower bound. -/
theorem ordinary_bound (large : 2^149 ≤ X) :
    61890312227474923184*X < 10^21*(losingBelow X).card := by
  have lower := full_periods X
  omega

theorem proportional (large : 2^149 ≤ X) :
    (61890312227474923184:ℝ)/10^21 < ((losingBelow X).card:ℝ)/X := by
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),mul_comm _ ((10:ℝ)^21)]
  exact_mod_cast ordinary_bound large

end Stripes.Share
