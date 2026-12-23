import TransferCounts
import UnbrokenPair

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

theorem by_index (b : Live k a n p d m y) (r : Reach d p (m+1) N) :
    (indexAt k a d (m+1) y=3 → ¬stops k a d p N m y) ∧
    (indexAt k a d (m+1) y=2 → stops k a d p N m y) := by
  obtain ⟨u,v,rule,eq⟩ := b.classify r
  have first := congrArg Prod.fst (rule.rule k rfl)
  simp only [pairAt] at first
  rw [eq,first]
  unfold outcome
  split_ifs <;> simp <;> omega

theorem congruent (same : k%2^d=l%2^d) (a t : ℕ) (f : Verdict) :
    count k a d 1 1 t f=count l a d 1 1 t f := by
  simp only [count,extend,show widthAt d 1=d by simp [widthAt],same]

def TwoSides (k l a d t : ℕ) :=
  count k a d 1 1 t .pending=0 ∧ 4*count k a d 1 1 t .lost=3*4^t ∧
  count l a d 1 1 t .pending=4 ∧ 12*count l a d 1 1 t .lost+32=11*4^t

theorem observed (tr : Transfer k a n p d) (pair : Paired a d k l)
    (first : indexAt k a d 2 1=3) (second : indexAt k a d 3 1=2)
    (same : k%2^d=x%2^d) (min : 2 ≤ t) (cap : baseOrder d p+3*(1+t) < 2^d) :
    TwoSides x l a d t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' min
  have r := reach_of_lt tr cap
  have early := r.earlier (by omega : 2 ≤ 1+(j+2))
  have next := r.earlier (by omega : 3 ≤ 1+(j+2))
  have start := (by_index (initial tr k rfl) early).1 first
  have secondLive : Live k a n p d 2 1 := ⟨tr,by decide,by decide,first⟩
  have close := (by_index secondLive next).2 second
  have open1 := mt (first_match tr early pair).mp start
  have open2 := mt (second_flip tr early pair start).mp (not_not.mpr close)
  have oddSide := four (tr.reflect pair) r open1 open2
  have left := two_rounds tr next start close j 0 1
  have right := two_rounds tr next start close j 1 0
  rw [waiting,congruent same] at left
  rw [losses,congruent same] at right
  refine ⟨by omega,?_,oddSide⟩
  rw [pow_succ _ (j+1)]
  omega

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

/-- These two single observations determine which parity keeps moving
    for the entire certified range. -/
theorem sample59 : indexAt 59 10 7 3 1=2 := by
  apply read_one (a:=138) (d:=10) (c:=18) (m:=1) (h:=30)
    (by decide) (by decide) (by decide)
  · exact linear_layer (by decide +kernel)
  · decide +kernel

theorem sample10228 : indexAt 10228 18 12 3 1=2 := by
  apply read_one (a:=4114) (d:=15) (c:=27) (m:=1) (h:=47)
    (by decide) (by decide) (by decide)
  · exact linear_layer (by decide +kernel)
  · decide +kernel

theorem at_ten (min : 2 ≤ t) (max : t ≤ 38) :
    TwoSides 59 78 10 7 t :=
  observed (ten.mpr (by decide : 59%128=59 ∨ 59%128=78)) (by unfold Paired Nat.ModEq;decide)
    (by simpa [indexAt,addr,leftIndex] using controls_ten.1) sample59 rfl min
    (by unfold baseOrder;omega)

theorem at_eighteen (min : 2 ≤ t) (max : t ≤ 1357) :
    TwoSides 2036 2077 18 12 t :=
  observed (eighteen.mpr (by decide : 10228%4096=2036 ∨ 10228%4096=2077)) (by unfold Paired Nat.ModEq;decide)
    (by simpa [indexAt,addr,leftIndex] using controls_eighteen.1) sample10228
    (by decide) min (by unfold baseOrder;omega)

theorem at_fifty_eight (t : ℕ) :
    joint 234959514 4060007839 58 32 (t+1) .pending=0 ∧
      joint 234959514 4060007839 58 32 (t+1) .lost=4^(t+1) := by
  obtain ⟨tr,divided⟩ := control58 (Or.inl rfl)
  have r := reach_of_lt tr (by decide : baseOrder 32 3+3*2 < 2^32)
  exact both_short tr r (by unfold Paired Nat.ModEq;decide)
    ((by_index (initial tr 234959514 rfl) r).2
      (by simpa [indexAt,addr,leftIndex] using divided)) t

end Stripes.Deep
