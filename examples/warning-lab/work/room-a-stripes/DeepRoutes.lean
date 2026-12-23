import SiblingTest

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Center Density Frequency Moments Run Reflection Finset

variable {a n p d m N k l x y z q j u v : ℕ}

/-- For arbitrary representatives of a live allowance word the next
    two bits suffice. The slope separates the two branch patterns. -/
theorem Live.classify (b : Live x a n p d m y) (r : Reach d p (m+1) N) :
    ∃ u v, Rule x a d m y u v ∧ (stops x a d p N m y ↔ u%2=v%2) := by
  have earlier := r.earlier (Nat.le_succ _)
  have band := b.band earlier
  have min := b.minimum earlier
  obtain ⟨u,hu,left⟩ := lift_word b.root earlier b.pos b.odd min.1
  obtain ⟨v,hv,right⟩ := lift_word b.root earlier b.pos (odd_right b.odd b.pos) min.2
  refine ⟨u,v,⟨hu,hv,?_⟩,?_⟩
  · intro k hk
    obtain ⟨l,h,row⟩ := (band k hk).decision r
    exact decode l h row (left k hk).1 (right k hk).1 (left k hk).2 (right k hk).2
  rw [b.stops_iff earlier,(left x rfl).1,(right x rfl).1]
  omega

def child (x d m i : ℕ) := extend x (widthAt d m) i

theorem Rule.live (rule : Rule x a d m y u v) (r : Reach d p m N)
    (b : Live x a n p d m y) (different : u%2≠v%2) :
    Live (child x d m u) a n p d (m+1) y ∧
    Live (child x d m v) a n p d (m+1) (y+2^m) := by
  have row := (four_cases rule.small rule.short).2
  rw [ite_eq_right different] at row
  have band := b.band r
  have left := band _ (stays _ _ u)
  have right := band _ (stays _ _ v)
  have bound := b.bound
  have eq := rule.rule _ (stays _ _ u)
  have other := rule.rule _ (stays _ _ v)
  rw [extend,lift_bits _ _ _ rule.small,row.1] at eq
  rw [extend,lift_bits _ _ _ rule.short,row.2.1] at other
  exact ⟨⟨left.root,b.odd,by rw [pow_succ];omega,congrArg Prod.fst eq⟩,
    ⟨right.root,odd_right b.odd b.pos,by rw [pow_succ];omega,congrArg Prod.snd other⟩⟩

theorem two_children (b : Live x a n p d m y) (r : Reach d p (m+1) N)
    (rule : Rule x a d m y u v) (different : u%2≠v%2) :
    (stops (child x d m u) a d p N (m+1) y ↔
      stops (child x d m v) a d p N (m+1) (y+2^m)) ↔ m=1 := by
  obtain ⟨left,right⟩ := rule.live (r.earlier (Nat.le_succ _)) b different
  exact siblings left right b.pos ((stays _ _ u).trans (stays _ _ v).symm) r

theorem move_second (t : Transfer k a n p d) (short : N < 2^d)
    (same : k%2^d=l%2^d) :
    stops l a d p N 2 1 ↔ stops k a d p N 2 1 := by
  have drift := same_motion t short (by decide : Odd 1) (by decide : 1 ≤ 2) (q:=0) same
  exact replace_high (drift.of_le (by omega))

theorem second_floor (t : Transfer k a n p d) (r : Reach d p 2 N)
    (first : ¬stops k a d p N 1 1) :
    High (slope k a d N 2 1) ((baseOrder d p:ℤ)+2) := by
  have b := initial t k rfl
  obtain ⟨u,v,rule,eq⟩ := b.classify r
  have live := (rule.live (r.earlier (by decide : 1 ≤ 2)) b (mt eq.mpr first)).1
  have drift := same_motion t r.short (by decide : Odd 1) (by decide : 1 ≤ 2) (q:=0)
    (l:=child k d 1 u) (stays _ _ u).symm
  have ok := (live.slope_floor r).sub (drift.of_le (by omega))
  norm_num only [sub_sub_cancel,Nat.cast_add,Nat.cast_one,Int.reduceAdd] at ok
  exact ok

theorem first_match (t : Transfer k a n p d) (r : Reach d p 2 N)
    (pair : Paired a d k l) : stops l a d p N 1 1 ↔ stops k a d p N 1 1 :=
  replace_high ((paired_motion t r.cover r.short (by decide : Odd 1)
    (by decide : 1 ≤ 1) pair).high.of_le (by omega))

/-- Once both first classes continue, exactly one parity sends
    pairs to the third split. -/
theorem second_flip (t : Transfer k a n p d) (r : Reach d p 2 N)
    (pair : Paired a d k l) (first : ¬stops k a d p N 1 1) :
    stops l a d p N 2 1 ↔ ¬stops k a d p N 2 1 := by
  have main := second_floor t r first
  have other := second_floor (t.reflect pair) r (mt (first_match t r pair).mp first)
  have exactDiff := paired_motion t r.cover r.short (by decide : Odd 1) (by decide : 1 ≤ 2) pair
  have opposite := mt (digit_change other main).mpr
    (show ¬ High _ ((baseOrder d p:ℤ)+2+1) from fun h => by
      have := exactDiff.le h;omega)
  unfold stops
  rw [Nat.cast_ofNat]
  constructor
  · exact fun l k => opposite (iff_of_true l k)
  intro k
  by_contra l
  exact opposite (iff_of_false l k)

end Stripes.Deep
