import ReflectLoss

noncomputable section
namespace Stripes.Reflection
open Run Frequency Density Window.Settling
open scoped Classical

variable {a n p k l d e u v b i : ℕ}

theorem Paired.words (pair : Paired a d k l) (le : e ≤ d) :
    Paired a e (k%2^e) (l%2^e) := by
  unfold Paired Nat.ModEq
  rw [Nat.add_mod_mod,Nat.mod_add_mod]
  exact pair.reduce le

theorem Paired.opposite (g : Shape a n p) (pair : Paired a d k l) (low : 1 ≤ d)
    (even : k%2=0) : l%2=1 := by
  have h : (k+l)%2=(a-1)%2 := pair.reduce low
  have := g.even
  have := g.size
  omega

/-- Both parities select the same d and e. Store only the two
    entrance words, so the result does not depend on auxiliary lifts. -/
structure Joined (a n d e u v : ℕ) : Prop where
  late : n < d
  lo : a < 2^d
  start : 4 ≤ d
  left : Pattern a 0 d e u
  right : Pattern a 1 d e v
  paired : Paired a e u v

theorem joined (g : Shape a n p) : ∃ d e u v, Joined a n d e u v := by
  obtain ⟨k,rem,one,_⟩ := g.obtained g.all_rows (by decide : 0 < 2)
  let h := Run.level k a p
  have lo : a < 2^h := (g.restrictions k).2.2
  have hit := (g.criterion lo).mpr ⟨one.1,rfl,one.2⟩
  obtain ⟨old,small,_⟩ := room g hit
  obtain ⟨l,large,pair⟩ := representatives a k (precision a (Run.cost k a) h)
  obtain ⟨other,price,_⟩ := near_seed g hit large pair
  have parity := pair.opposite g (by unfold precision;omega) rem
  obtain ⟨le,lv,high⟩ := (g.criterion lo).mp other
  have two : Qualifies l a p := ⟨le,high⟩
  have width : Run.width l a p=Run.width k a p := by rw [Run.width,Run.width,Run.level,Run.level,price]
  have even := g.pattern g.all_rows one
  have odd := g.pattern g.all_rows two
  rw [rem] at even
  rw [parity,← lv,width] at odd
  exact ⟨_,_,_,_,g.mature k,lo,old,even,odd,
    pair.words (by unfold precision;omega : Run.width k a p ≤ precision a (Run.cost k a) h)⟩

theorem parity_of_word (label : cylinder a b d e u) (rem : k%2^e=u) : k%2=b := by
  have dv : 2 ∣ 2^e := dvd_pow_self _ (by have := label.1;omega : e ≠ 0)
  rw [← Nat.mod_mod_of_dvd k dv,rem,label.2.2.1]

theorem Joined.entry (row : Joined a n d e u v) (k i : ℕ) :
    Seed k a i ↔ i=d ∧ (k%2^e=u ∨ k%2^e=v) := by
  constructor
  · intro hit
    rcases (show k%2=0 ∨ k%2=1 by omega) with h|h
    · have t := (row.left.1.2.2.2 k i h).mp hit
      exact ⟨t.1,Or.inl t.2⟩
    · have t := (row.right.1.2.2.2 k i h).mp hit
      exact ⟨t.1,Or.inr t.2⟩
  · rintro ⟨rfl,h|h⟩
    · exact (row.left.1.2.2.2 _ _ (parity_of_word row.left.1 h)).mpr ⟨rfl,h⟩
    · exact (row.right.1.2.2.2 _ _ (parity_of_word row.right.1 h)).mpr ⟨rfl,h⟩

theorem Joined.off (row : Joined a n d e u v) (lo : a < 2^i)
    (miss : ¬(i=d ∧ (k%2^e=u ∨ k%2^e=v))) : loss (cleared k) a i=0 := by
  rcases (show k%2=0 ∨ k%2=1 by omega) with h|h
  · exact row.left.2.1 k i h lo (by omega)
  · exact row.right.2.1 k i h lo (by omega)

theorem Joined.width (row : Joined a n d e u v) : e=d-1 ∨ e=d-2 :=
  row.left.2.2.imp And.left And.left

end Stripes.Reflection
