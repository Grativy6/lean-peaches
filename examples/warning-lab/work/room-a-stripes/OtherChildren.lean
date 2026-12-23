import ThreeFamilies
import EveryDepth

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open Stripes.Continue Deep
open scoped Classical
variable {v : ℕ}

def Here (A m y : ℕ) := (A=394 ∧ 2 ≤ m ∧ y=3) ∨ (A=650 ∧ 3 ≤ m ∧ y=5)

theorem Here.info (site : Here A m y) :
    A=addr 10 7 y ∧ A < 2^(7+m) ∧ 394 ≤ A := by
  rcases site with ⟨rfl,old,rfl⟩|⟨rfl,old,rfl⟩
  · exact ⟨rfl,(show 394 < 2^9 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)),by decide⟩
  exact ⟨rfl,(show 650 < 2^10 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)),by decide⟩

theorem Here.incoming (site : Here A m y) (large : 3 ≤ symbol k A (7+m)) :
    Live k 10 4 3 7 m y := by
  rcases site with ⟨rfl,old,rfl⟩|⟨rfl,old,rfl⟩
  · have below := stay_left (by decide : 4 ≤ 9) (by decide : 394 < 2^9)
      (by omega : 9 ≤ 7+m) k
    obtain ⟨root,cap⟩ := right_parent le_rfl (by decide) (large.trans below)
    exact ⟨root,by decide,(by decide : 3 < 2^2).trans_le (Nat.pow_le_pow_right (by decide) old),
      le_antisymm (below.trans cap) large⟩
  have below := stay_left (by decide : 4 ≤ 10) (by decide : 650 < 2^10)
    (by omega : 10 ≤ 7+m) k
  obtain ⟨root,cap⟩ := right_parent (by decide) (le_refl 9) (large.trans below)
  exact ⟨root,by decide,(by decide : 5 < 2^3).trans_le (Nat.pow_le_pow_right (by decide) old),
    le_antisymm (below.trans cap) large⟩

theorem quiet (big : 394 ≤ A) (low : A < 2^q) (late : q ≤ 13) (cap : symbol k A q ≤ 2) :
    loss (cleared k) A q=0 := by
  have old := mature (by omega) low
  have no : ¬Seed k A q := by
    intro hit
    have := (locate old hit).short
    have := tri_mono (by omega : q+1 ≤ 14)
    have : tri 14=105 := by decide
    omega
  exact (last_two le_rfl low old cap no).2.2

theorem match_live (site : Here A m y) (old : m ≤ 6) (s : Live b 10 4 3 7 m y)
    (parity : b%2=k%2) (large : 3 ≤ symbol k A (7+m)) :
    k%2^(widthAt 7 m)=b%2^(widthAt 7 m) := by
  have h := site.incoming large
  have := ten.mp h.root
  have := ten.mp s.root
  exact live_equal h s (early_budget (by omega)) (by omega)

theorem local_rule (site : Here A m y) (old : m ≤ 6) (s : Live b 10 4 3 7 m y)
    (rule : Rule b 10 7 m y u v) (parity : b%2=k%2) :
    loss (cleared k) A (7+m) =
      if k%2^(widthAt 7 m)=b%2^(widthAt 7 m) ∧ highBits k (widthAt 7 m) ∈ paid u v
      then 2 else 0 := by
  by_cases same : k%2^(widthAt 7 m)=b%2^(widthAt 7 m)
  · simp only [and_iff_right same,site.info.1]
    exact rule.cost (s.band (early_budget (by omega))) same
  have low := mt (match_live site old s parity) same
  rw [quiet site.info.2.2 site.info.2.1 (by omega) (by omega),ite_eq_right (fun h => same h.1)]

theorem separated_row (site : Here A m y) (le : m ≤ 6) (s : Live b 10 4 3 7 m y)
    (seen : indexAt b 10 7 (m+1) y=2) (parity : b%2=k%2) :
    symbol k A (7+(m+1)) ≤ 2 ∧ loss (cleared k) A (7+m)=
      if k%2^(widthAt 7 m)=b%2^(widthAt 7 m) ∧
        highBits k (widthAt 7 m)%2≠highBits b (widthAt 7 m)%2 then 2 else 0 := by
  have reach := early_budget (by omega : m+1 ≤ 7)
  obtain ⟨u,v,rule⟩ := (s.band (reach.earlier (Nat.le_succ _))).rule reach
  have first := congrArg Prod.fst (rule.rule b rfl)
  simp only [pairAt,seen] at first
  have eq : u%2=v%2 ∧ u%2=highBits b (widthAt 7 m)%2 := by
    unfold outcome at first
    split_ifs at first <;> simp at first;omega
  constructor
  · have down := stay_left (by omega : 4 ≤ 7+m) site.info.2.1
      (by omega : 7+m ≤ 7+(m+1)) k
    by_contra! high
    have rem := match_live site le s parity (by omega)
    have next := congrArg Prod.fst (rule.rule k rem)
    rw [outcome,ite_eq_left eq.1] at next
    rw [site.info.1] at high
    change 3 ≤ indexAt k 10 7 (m+1) y at high
    simp only [pairAt] at next
    split at next <;> simp at next <;> omega
  have bound : highBits k (widthAt 7 m) < 4 := Nat.mod_lt _ (by decide)
  have test : highBits k (widthAt 7 m) ∈ paid u v ↔
      highBits k (widthAt 7 m)%2≠highBits b (widthAt 7 m)%2 := by
    rw [paid,mem_filter,mem_range,and_iff_right bound,outcome,ite_eq_left eq.1,eq.2]
    split
    · rename_i h
      exact iff_of_false (by decide) (fun miss => miss h)
    exact iff_of_true rfl (by assumption)
  simp only [local_rule site le s rule parity,test]

end Stripes.Lifted
