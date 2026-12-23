import DeepWords

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Center Density Frequency Moments Polynomial

variable {x a n p d m N k y h q i j : ℕ}

theorem Band.pair (b : Band x a n p d m y) (r : Reach d p (m+1) N)
    (same : k%2^(widthAt d (m+1))=x%2^(widthAt d (m+1))) :
    pairAt k a d m y=pairAt x a d m y := by
  obtain ⟨u,v,rule⟩ := b.rule r
  rw [width_next _ (b x rfl).pos] at same
  have low := trim (Nat.le_add_right _ _) same
  have eq : highBits k (widthAt d m)=highBits x (widthAt d m) := (digit_agree low 2).mp same
  rw [rule.rule _ low,rule.rule x rfl,eq]

theorem before (t : Transfer x a n p d) (r : Reach d p (m+1) N)
    (odd : Odd y) (lt : y < 2^m)
    (child : (pairAt x a d m y).1=3 ∨ (pairAt x a d m y).2=3) :
    Live x a n p d m y := by
  have parent := r.earlier (Nat.le_succ m)
  obtain ⟨_,s,_,start⟩ := t.parent r.cover r.short
  obtain ⟨_,j,w,_,cap⟩ := Frequency.content_bound start m lt
  have eq := short_index t parent odd lt
  unfold poly at eq
  rw [w.degree] at eq
  have old : 1 ≤ m := by
    by_contra! bad
    rw [show m=0 by omega,pow_zero] at lt
    obtain ⟨_,h⟩ := odd
    omega
  have first := short_index t r odd (by rw [pow_succ];omega)
  have last := short_index t r (odd_right odd old) (by rw [pow_succ];omega)
  have count := Flow.balance x (address t.seed.1 lt)
  rw [← indexAt, Nat.add_assoc d,← plus,← indexAt,← indexAt] at count
  refine ⟨t,odd,lt,?_⟩
  simp only [pairAt] at child
  omega

theorem previous (pos : 1 ≤ m) (odd : Odd y) (lt : y < 2^(m+1)) :
    ∃ j < 2^m, Odd j ∧ (y=j ∨ y=j+2^m) := by
  rw [pow_succ] at lt
  by_cases early : y < 2^m
  · exact ⟨_,early,odd,Or.inl rfl⟩
  have dv : 2 ∣ 2^m := dvd_trans (by decide : 2 ∣ 2^1) (pow_dvd_pow _ pos)
  refine ⟨y-2^m,by omega,?_,Or.inr (by omega)⟩
  obtain ⟨i,h⟩ := odd
  exact ⟨(y-2^m)/2,by omega⟩

/-- At a live disk the allowance need only be known through the
    initial transfer word plus two bits per retained split. -/
theorem Live.band (b : Live x a n p d m y) (r : Reach d p m N) : Band x a n p d m y := by
  induction m generalizing y with
  | zero => have := b.pos;omega
  | succ m ih =>
    by_cases zero : m=0
    · subst m
      have bound := b.bound
      obtain ⟨i,hi⟩ := b.odd
      rw [show y=1 by norm_num at bound;omega]
      exact initial b.root
    obtain ⟨j,lt,odd,side⟩ := previous (by omega : 1 ≤ m) b.odd b.bound
    have child : (pairAt x a d m j).1=3 ∨ (pairAt x a d m j).2=3 := by
      rcases side with h|h
      · exact Or.inl (show indexAt x a d (m+1) j=3 by rw [← h,b.here])
      · exact Or.inr (show indexAt x a d (m+1) (j+2^m)=3 by rw [← h,b.here])
    have band := ih (before b.root r odd lt child) (r.earlier (Nat.le_succ m))
    intro k hk
    have both := band.pair r hk
    refine ⟨b.root.move (trim (width_base d _) hk.symm),b.odd,b.bound,?_⟩
    have here := b.here
    rcases side with h|h
    · rw [h] at here ⊢
      exact (congrArg Prod.fst both).trans here
    · rw [h] at here ⊢
      exact (congrArg Prod.snd both).trans here

end Stripes.Deep
