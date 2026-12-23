import BrokenFractions

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

open Window.Roots (places)
open scoped Classical

variable {b r s X : ℕ} {S : Finset ℕ}

def members (b d X : ℕ) := (range X).filter (fun k => k%2^d=b)
def shortfalls (b d X : ℕ) :=
  (members b d X).filter (fun k => (places k).card+2 ≤ k)

/-- A fixed positive margin above r/s at all sufficiently large
    ordinary cutoffs. This does not assume that a limit exists. -/
def above (b d r s : ℕ) :=
  ∃ M > 0, ∃ B, ∀ X ≥ B, 0 < (members b d X).card ∧
    (M*r+1)*(members b d X).card ≤ M*s*(shortfalls b d X).card

theorem member_period (low : b < 2^d) (le : d ≤ e) (j : ℕ) :
    (members b d (2^e*j)).card=j*2^(e-d) := by
  have same : members b d (2^e*j)=RunMass.before (2^e*j) e (extensions e d b) := by
    ext k
    simp only [members,RunMass.before,extensions,mem_filter,mem_range,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le),and_iff_right (Nat.mod_lt k (Nat.two_pow_pos e))]
  rw [same,RunMass.period (S:=extensions e d b) (e:=e) (fun _ h => mem_range.mp (mem_filter.mp h).1),extension_count low le]

theorem bounds (low : b < 2^d) (c : Covers b d e S) (X : ℕ) :
    X/2^e*S.card ≤ (shortfalls b d X).card ∧
      (members b d X).card ≤ (X/2^e+1)*2^(e-d) := by
  have le : 2^e*(X/2^e) ≤ X := by rw [mul_comm];exact Nat.div_mul_le_self _ _
  have hi : X ≤ 2^e*(X/2^e+1) := (Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)).le
  rw [← RunMass.period c.small,← member_period low c.fits]
  constructor
  · apply card_le_card
    intro k hk
    obtain ⟨inside,mem⟩ := mem_filter.mp hk
    obtain ⟨eq,paid⟩ := c.sound k mem
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨range_mono le inside,eq⟩,paid⟩
  exact card_le_card (filter_subset_filter _ (range_mono hi))

theorem margin {D L H A : ℕ} (win : r*D < s*A) (big : 2*r*D+1 ≤ m)
    (low : m*A ≤ L) (high : H ≤ (m+1)*D) :
    (2*D*r+1)*H ≤ 2*D*s*L := by
  have extra := Nat.mul_le_mul_left m (show r*D+1 ≤ s*A from win)
  have enough := Nat.mul_le_mul_left s low
  have claim : (2*D*r+1)*(m+1) ≤ 2*s*L := by
    linarith only [extra,enough,big]
  calc
    _ ≤ (2*D*r+1)*((m+1)*D) := Nat.mul_le_mul_left _ high
    _ = (2*D*r+1)*(m+1)*D := by ring
    _ ≤ 2*s*L*D := Nat.mul_le_mul_right _ claim
    _ = _ := by ring

theorem ordinary (low : b < 2^d) (rate : exceeds b d r s) : above b d r s := by
  obtain ⟨e,S,c,win⟩ := rate
  refine ⟨2*2^(e-d),by positivity,2^e*(2*r*2^(e-d)+1),fun X h => ?_⟩
  obtain ⟨first,last⟩ := bounds low c X
  have big := (Nat.le_div_iff_mul_le (Nat.two_pow_pos e)).mpr (by
    rw [mul_comm];exact h : (2*r*2^(e-d)+1)*2^e ≤ X)
  refine ⟨card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_range.mpr ?_,Nat.mod_eq_of_lt low⟩⟩,
    margin win big first last⟩
  have bound := Nat.le_mul_of_pos_right (2^e) (by omega : 0 < 2*r*2^(e-d)+1)
  exact low.trans_le ((Nat.pow_le_pow_right (by decide) c.fits).trans (bound.trans h))

theorem four_ordinary :
    above 78 7 11 12 ∧ above 59 7 3 4 ∧
    above 14 5 47 48 ∧ above 27 5 15 16 :=
  ⟨ordinary (by decide) four_strict.1,ordinary (by decide) four_strict.2.1,
    ordinary (by decide) four_strict.2.2.1,ordinary (by decide) four_strict.2.2.2⟩

end Stripes.Deep
