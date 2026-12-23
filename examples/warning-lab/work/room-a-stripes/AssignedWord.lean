import LocatorTest
import ReflectionLaw

noncomputable section
namespace Stripes.Locator
open Center Run Reflection Frequency Finset

variable {a n p k b d e u v : ℕ}

def Assigned (k n p : ℕ) : Prop := gap k=p ∧ length k=n

theorem exact_gap (g : Shape a n p) (high : High (moment a k 1) ((n:ℤ)-p)) :
    gap k=p ∧ Exact (w k 2:ℚ) ((p:ℤ)-1) := by
  have h := (g.forced_bit (Nat.mod_lt k (by decide : 0<2)) rfl
    (high.of_le (by have := g.length;omega)))
  have nz : 0 < k-k%2 := by have := h.1.ne_zero;omega
  have := (Address.nat_price nz).unique h.1
  exact ⟨by unfold gap;have := g.gap;omega,h.2⟩

theorem selected_iff (g : Shape a n p) (k : ℕ) :
    Assigned k n p ↔ High (moment a k 1) ((n:ℤ)-p) := by
  have large := g.gap
  have long := g.length
  constructor
  · rintro ⟨picked,size⟩
    have big : 2 ≤ k := by
      by_contra! low
      rw [gap,Nat.mod_eq_of_lt low,Nat.sub_self,Nat.factorization_zero] at picked
      simp at picked
      omega
    have v := (gap_price big).2
    rw [picked] at v
    have cost : Exact (value p k) ((n:ℤ)-p-1) := by
      rw [length,picked] at size
      exact ⟨nonzero large k,by omega⟩
    have diff := separated g v
    have neg : Exact (-(value p k-moment a k 1)) ((n:ℤ)-p-1) :=
      ⟨neg_ne_zero.mpr diff.ne,by rw [padicValRat.neg,diff.eq]⟩
    have next := cancel_equal cost neg
    rw [← sub_eq_add_neg,sub_sub_cancel] at next
    exact next.of_le (by omega)
  · intro h
    obtain ⟨pick,fee⟩ := exact_gap g h
    have cost := (separated g fee).add (h.of_le (by omega))
    rw [sub_add_cancel] at cost
    exact ⟨pick,by rw [length,pick,cost.eq];omega⟩

theorem same_place (g : Shape a n p) (seed : Seed b a d) (parity : b%2=k%2) :
    Assigned k n p ↔ k%2^(n-1)=b%2^(n-1) := by
  obtain ⟨gapB,lengthB,_⟩ := locate g seed
  have good := (selected_iff g b).mp ⟨gapB,lengthB⟩
  have price : ((n-1:ℕ):ℤ)+1-p=(n:ℤ)-p := by have := g.length;omega
  rw [selected_iff g,eq_comm (a:=k%2^(n-1)),← g.reflect parity,price]
  exact ⟨fun h => h.sub good,fun h => by simpa using h.add good⟩

theorem word_iff (g : Shape a n p) (row : Joined a n d e u v) (k : ℕ) :
    Assigned k n p ↔ k%2^(n-1)=u%2^(n-1) ∨ k%2^(n-1)=v%2^(n-1) := by
  have even := row.left.1.2.2.1
  have odd := row.right.1.2.2.1
  have left : Seed u a d := (row.entry u d).mpr ⟨rfl,Or.inl (Nat.mod_eq_of_lt row.left.1.2.1)⟩
  have right : Seed v a d := (row.entry v d).mpr ⟨rfl,Or.inr (Nat.mod_eq_of_lt row.right.1.2.1)⟩
  have atLeast : 1 ≤ n-1 := by have := g.gap;have := g.length;omega
  rcases (show k%2=0 ∨ k%2=1 by omega) with low|low
  · rw [same_place g left (even.trans low.symm),or_iff_left]
    intro h
    have := parity_of_mod atLeast h
    omega
  · rw [same_place g right (odd.trans low.symm),or_iff_right]
    intro h
    have := parity_of_mod atLeast h
    omega

end Stripes.Locator
