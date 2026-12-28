import SideCharge

noncomputable section
namespace Fragments
open Stripes Stripes.Deep Stripes.Share Stripes.Reentry Stripes.Continue Stripes.Reflection
open Window.Roots (places)
open Finset
open scoped Classical

theorem seven_price {e x z : ℕ} (le : e+3≤83) (small : z<2^(e+3)) (eq : z%2^e=x) :
    Price (seven e x z) 7 := by
  have C : Small (seven e x z) := fun _ h => mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1
  exact by_scale (minus (short_extension _ (by omega : e≤83))
    (short_extension _ le) (Nat.le_add_right _ _)) C le (by rw [seven_card le small eq,mul_comm])

theorem levy {x q : ℕ} {S : Finset ℕ} (tr : Transfer x 10 4 3 7)
    (lo : x<128) (B : NewWords x S) (short : Small S) (add : Price S 7)
    (price : Price (lost x 10 7 38) q) : Price (firstAndLater x S) (q+7) := by
  have reach := reach_of_lt tr (by decide : baseOrder 7 3+3*(1+38)<2^7)
  obtain ⟨old,h⟩ := words_spec tr lo reach
  have E : lost x 10 7 38=words x 10 7 38 := by
    ext i
    rw [lost,RunMass.before,mem_filter,mem_range]
    exact ⟨fun ⟨L,H⟩ => by rwa [Nat.mod_eq_of_lt L] at H,
      fun H => ⟨old.small i H,by rwa [Nat.mod_eq_of_lt (old.small i H)]⟩⟩
  rw [E] at price
  apply price.join add
  apply disjoint_left.mpr
  intro i I J
  have p := h i (by rwa [Nat.mod_eq_of_lt (old.small i I)])
  have z := (B i (by rwa [Nat.mod_eq_of_lt (short i J)])).2.1
  exact Verdict.noConfusion (p.symm.trans z)

theorem rates59 : Price grid59 13 := by
  have T : Transfer 59 10 4 3 7 := ten.mpr (by decide)
  refine levy T (by decide) odd_gain.1
    (fun _ h => mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1)
    (seven_price (by decide) (by decide) (by decide)) ?_
  apply trails T (by decide) (by decide) (by decide) (by decide) (q:=0)
  · intro i l h
    have H := (at_ten l h).2.1
    omega
  · exact .inl rfl

theorem rates78 : Price grid78 208 := by
  have T : Transfer 78 10 4 3 7 := ten.mpr (by decide)
  refine levy T (by decide) even_gain.1
    (fun _ h => mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1)
    (seven_price (by decide) (by decide) (by decide)) ?_
  refine charge (discounted T (by decide) (by decide) (by decide) (by decide) ?_)
  · intro i l h
    exact (at_ten l h).2.2

theorem together : Price stripes 227 := by
  have eq (x : ℕ) : Deep.immediate 83 x=Share.immediate 7 x := by
    unfold Deep.immediate Share.immediate
    rfl
  have l : Price grid14 211 := by
    rw [grid14,eq]
    exact fuse (ten.mpr (by decide : 78%128=59 ∨ 78%128=78)) (by decide) low78.1 rates78
  have r : Price grid27 16 := by
    rw [grid27,eq]
    exact fuse (ten.mpr (by decide : 59%128=59 ∨ 59%128=78)) (by decide) low59.1 rates59
  apply l.join r
  apply disjoint_left.mpr
  intro i L R
  have small := low14.1.small i L
  have a := (low14.1.sound i (by rw [Nat.mod_eq_of_lt small];exact L)).1
  have b := (low27.1.sound i (by rw [Nat.mod_eq_of_lt small];exact R)).1
  omega

theorem priced : ∃ S, Grid S ∧ Price S 825 := by
  obtain ⟨T,qty,small,charge,paid⟩ := assemble sides no_overlap
  have apart : Disjoint stripes T := by
    apply disjoint_left.mpr
    intro i a b
    have low := small i b
    have high := (stripe_hit (k:=i) (by rw [modulus,Nat.mod_eq_of_lt low];exact a)).1
    have := outside (paid i (by rw [Nat.mod_eq_of_lt low];exact b)).2
    omega
  refine ⟨stripes ∪ T,⟨?_,?_,?_,?_⟩,together.join charge apart⟩
  · rw [card_union_of_disjoint apart,stripes_count,qty,Share.value]
    rfl
  · intro k h
    exact (mem_union.mp h).elim stripe_bound (small k)
  · intro k h
    exact (mem_union.mp h).elim (fun w => (stripe_hit w).2) (fun w => (paid k w).1)
  intro k h bit
  rcases mem_union.mp h with left|right
  · exact left
  have := outside (paid _ right).2
  omega

end Fragments
