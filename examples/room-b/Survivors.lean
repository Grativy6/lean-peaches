import Quota

/- Count pasts where both chronological suffixes remain possible.
   The right side depends only on the initial length and whether
   the two-choice cap is in force. -/
noncomputable section
namespace Survivors
open scoped Classical
open GapWord Pattern Flow Hidden Earned Masks Finset Totals Packets Quota
variable {μ : Tree} {w : Rates} {N D f : ℕ} {b : Bool}

def hasPair (μ : Tree) (p : Word) : ℕ := if TruePair.history μ p 3 then 1 else 0
def count (μ : Tree) (N : ℕ) := ∑ p ∈ words N, hasPair μ p

def row (b : Bool) (N f : ℕ) :=
  N.choose f - (∑ r ∈ range (N+1), limit b (ways r f)) - limit b (N.choose f)

def minimum (b : Bool) (N : ℕ) := ∑ f ∈ range (N+1), row b N f

theorem charge (a : optimal w 0 N D) (h : Shows μ w) (p : Word) (l : p.length=N) :
    1 ≤ hasPair μ p + gone (hc μ p) + gone (ch μ p) := by
  unfold hasPair gone
  rw [Together.on_both a h _ l]
  have x : 0≤hc μ p := h.nonneg _
  have y : 0≤ch μ p := h.nonneg _
  rcases eq_or_lt_of_le x with x|x
  · rw [← x,ite_eq_left rfl];omega
  rcases eq_or_lt_of_le y with y|y
  · rw [← y,ite_eq_left rfl];omega
  rw [ite_eq_left (And.intro x y)]
  omega

theorem heldCap (a : optimal w 0 N D) (k : keeps μ w N D)
    (tag : b=true → tagged μ N D) (pos : 0<f) :
    (∑ p∈byCount N f, gone (hc μ p)) ≤ ∑ r∈range (N+1), limit b (ways r f) := by
  have map : ∀ p∈byCount N f, GapWord.last p ∈ range (N+1) := by
    intro p e
    exact mem_range.mpr (Nat.lt_succ_of_le ((in_range p).trans_eq ((by_count _ _ _).mp e).1))
  rw [← sum_fiberwise_of_maps_to map]
  refine sum_le_sum fun r g => ?_
  have slice : (byCount N f).filter (fun p => GapWord.last p=r)=fibre N r f := by
    ext p
    rw [mem_filter,by_count,member]
    tauto
  rw [slice]
  exact Quota.left a k tag pos (Nat.le_of_lt_succ (mem_range.mp g))

theorem row_le (a : optimal w 0 N D) (k : keeps μ w N D)
    (tag : b=true → tagged μ N D) (f : ℕ) :
    row b N f ≤ ∑ p∈byCount N f, hasPair μ p := by
  by_cases z : f=0
  · subst f
    have live := (RoomB.result (RoomB.bridge.mpr a)).2.2.2 μ k.shown
    rw [Masks.zero,sum_singleton,hasPair,ite_eq_left live,row,Nat.choose_zero_right]
    omega
  have all : (∑ _p∈byCount N f, (1:ℕ)) ≤
      ∑ p∈byCount N f, (hasPair μ p + gone (hc μ p) + gone (ch μ p)) :=
    sum_le_sum (fun p e => charge a k.shown p ((by_count _ _ _).mp e).1)
  rw [sum_const,smul_eq_mul,mul_one,total_count,sum_add_distrib,sum_add_distrib] at all
  have h := heldCap a k tag (Nat.pos_of_ne_zero z)
  have m := Quota.right a k tag f
  unfold row
  omega

theorem bound (a : optimal w 0 N D) (k : keeps μ w N D)
    (tag : b=true → tagged μ N D) : minimum b N ≤ count μ N := by
  have map : ∀ p∈words N, changes p ∈ range (N+1) := by
    intro p e
    have l := (count_le p).trans (in_range p)
    exact mem_range.mpr (Nat.lt_succ_of_le (l.trans_eq ((membership p N).mp e)))
  rw [count,← sum_fiberwise_of_maps_to map]
  exact sum_le_sum fun f _ => row_le a k tag f

end Survivors
