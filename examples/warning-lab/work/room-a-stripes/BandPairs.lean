import BandCount

namespace Stripes.Binary
open Expansion Finset

variable {m : ℕ} {F : Finset (ℕ × ℕ)}

/-- Even adjacent exceptions must straddle two different harmonic
    scales at a common offset. -/
theorem adjacent_cost (late : 28 ≤ m) (first : Miss m) (second : Miss (m+1)) :
    ∃ q i j u, Pressure m q i u ∧ Pressure (m+1) (q+1) j u ∧
      4*2^q < m+3*(m+1).log2+34 ∧ m ≤ 6*2^q+4*m.log2+20 := by
  obtain ⟨q,i,u,left⟩ := pressure late first
  obtain ⟨r,j,v,right⟩ := pressure (by omega) second
  have high := tiny_log left.late
  have low := tiny_log right.late
  have overlap : bandLo (m+1) < bandHi m := by
    unfold bandLo bandHi
    omega
  have eq := shared_offset left right (by omega) overlap
  subst v
  have price := left.order.unique right.order
  have qs := left.scale
  have rs := right.scale
  have change : r=q+1 := by omega
  subst r
  have a := left.height
  have b := right.upper
  have pos := right.low
  have top := left.high
  rw [pow_succ] at pos top
  exact ⟨q,i,j,u,left,right,by omega,by omega⟩

def failsAt (z : ℕ × ℕ) :=
  28 ≤ z.1 ∧ Mirror z.1 z.2 ∧ ¬Full z.1 (right 1 3 z.1 z.2)

theorem by_width (bad : ∀ z ∈ F, failsAt z) :
    F.card ≤ (F.image Prod.fst).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro z mem
    exact mem_image_of_mem _ mem
  intro x hx y hy eq
  obtain ⟨a,u⟩ := x
  obtain ⟨b,v⟩ := y
  change a=b at eq
  subst b
  obtain ⟨late,left,first⟩ := bad _ hx
  obtain ⟨_,right,second⟩ := bad _ hy
  have ue : u=v := miss_unique late left right first second
  rw [ue]

theorem doubling_count (M : ℕ)
    (bad : ∀ z ∈ F, failsAt z ∧ M ≤ z.1 ∧ z.1 ≤ 2*M) : F.card ≤ 4 := by
  apply (by_width (fun z mem => (bad z mem).1)).trans
  apply four_per_doubling M
  intro k mem
  obtain ⟨z,inside,rfl⟩ := mem_image.mp mem
  obtain ⟨⟨late,mir,lost⟩,low,high⟩ := bad z inside
  exact ⟨late,⟨_,mir,lost⟩,low,high⟩

theorem total_count (d : ℕ)
    (bad : ∀ z ∈ F, failsAt z ∧ z.1 ≤ 12000000*2^d) : F.card ≤ 4*d := by
  apply (by_width (fun z mem => (bad z mem).1)).trans
  apply cumulative d
  intro k mem
  obtain ⟨z,inside,rfl⟩ := mem_image.mp mem
  obtain ⟨⟨late,mir,lost⟩,high⟩ := bad z inside
  exact ⟨late,⟨_,mir,lost⟩,high⟩

end Stripes.Binary
