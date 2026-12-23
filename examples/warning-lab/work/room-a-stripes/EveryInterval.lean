import StripeOrigin
import NoPeriod
import RootDensity

namespace Stripes.Intervals
open Window.Roots Window.Settling Filter Topology

/-- The next one of the six direct losses. The last step may cross
    a period boundary. The largest jump is from 46 to 91. -/
def next (r : ℕ) : ℕ :=
  if r ≤ 14 then 14 else if r ≤ 27 then 27 else if r ≤ 46 then 46
  else if r ≤ 91 then 91 else if r ≤ 110 then 110 else if r ≤ 123 then 123 else 142

theorem distance (r : ℕ) (small : r < 128) :
    r ≤ next r ∧ next r < r+45 ∧
    (next r=14 ∨ next r=27 ∨ next r=46 ∨ next r=91 ∨
      next r=110 ∨ next r=123 ∨ next r=142) := by
  unfold next
  split_ifs <;> omega

theorem every_forty_five (s : ℕ) :
    ∃ k : ℕ, s ≤ k ∧ k < s+45 ∧ (places k).card+2 ≤ k := by
  obtain ⟨lo,hi,six⟩ := distance (s%128) (Nat.mod_lt _ (by decide))
  let k := next (s%128)+128*(s/128)
  have same : k%128=next (s%128)%128 := Nat.add_mul_mod_self_left _ _ _
  have drop : loss (cleared k) 10 7=2 := by
    rw [first_loss,← Nat.mod_mod_of_dvd k (by decide : 32 ∣ 128),same]
    rcases six with eq|eq|eq|eq|eq|eq|eq <;> rw [eq] <;> decide
  rw [cleared_loss] at drop
  have bound : (places k).card+2 ≤ k :=
    places_of_gap (drop.ge.trans (loss_le _ (by decide : 10 < 2^7)))
  exact ⟨k,by unfold k;omega,by unfold k;omega,bound⟩

/-- Pull the guaranteed loss back through a positive-slope affine
    map, retaining the original congruence on the input. -/
theorem refine_affine (u v h a m : ℕ) (hu : 0 < u) (hm : 0 < m) :
    ∃ c d : ℕ, 0 < d ∧ m ∣ d ∧ ∀ k : ℕ, k ≡ c [MOD d] →
      k ≡ a [MOD m] ∧ (places (u*k+v)).card+2*h ≤ u*k+v := by
  obtain ⟨d,z,pos,mul,_,paid⟩ := Full.subprogression h (u*a+v) (u*m) (Nat.mul_pos hu hm)
  let y := d*(u*a+v)+z
  have shifted : y ≡ z [MOD d] := Nat.ModEq.modulus_mul_add
  have le : u*a+v ≤ y := by
    have := Nat.mul_le_mul_right (u*a+v) (show 1 ≤ d from pos)
    unfold y
    omega
  obtain ⟨t,eq⟩ := (Nat.modEq_iff_dvd' le).mp (paid y shifted).1.symm
  have image : u*(a+m*t)+v=y := by
    rw [← Nat.add_sub_of_le le,eq]
    ring
  have div := dvd_trans (Nat.dvd_mul_left m u) mul
  refine ⟨a+m*t,d,pos,div,?_⟩
  intro k rem
  have below : a+m*t ≡ a [MOD m] := Nat.add_mul_mod_self_left _ _ _
  have high := (rem.mul_left u).add_right v
  rw [image] at high
  exact ⟨(rem.of_dvd div).trans below,(paid _ (high.trans shifted)).2⟩

/-- A common subprogression works for any finite collection of tests.
    The lower bounds on different affine forms may differ. -/
theorem simultaneous {ι : Type} (s : Finset ι) (u v h : ι → ℕ)
    (positive : ∀ i ∈ s, 0 < u i) (a m : ℕ) (hm : 0 < m) :
    ∃ c d : ℕ, 0 < d ∧ m ∣ d ∧ ∀ k : ℕ, k ≡ c [MOD d] →
      k ≡ a [MOD m] ∧ ∀ i ∈ s, (places (u i*k+v i)).card+2*h i ≤ u i*k+v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a,m,hm,dvd_refl _,fun k rem => ⟨rem,by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨b,n,big,dv,prev⟩ := ih (fun j hj => positive j (Finset.mem_insert_of_mem hj))
    obtain ⟨c,d,pos,div,force⟩ :=
      refine_affine (u i) (v i) (h i) b n (positive i (Finset.mem_insert_self _ _)) big
    refine ⟨c,d,pos,dvd_trans dv div,?_⟩
    intro k rem
    obtain ⟨old,new⟩ := force k rem
    obtain ⟨base,paid⟩ := prev k old
    refine ⟨base,?_⟩
    intro j mem
    rcases Finset.mem_insert.mp mem with rfl|prior
    · exact new
    · exact paid j prior

/-- However many consecutive allowances and however many missing
    pairs per allowance are requested, a whole progression of starting
    points works. Every missing fraction can be made small as well. -/
theorem losing_blocks (length h a m start : ℕ) (hm : 0 < m) {ε : ℝ} (he : 0 < ε) :
    ∃ b d : ℕ, start < b ∧ 0 < d ∧ m ∣ d ∧
      ∀ n : ℕ, b+d*n ≡ a [MOD m] ∧ ∀ j < length,
        let k := b+d*n+j
        (places k).card+2*h ≤ k ∧ ((k-(places k).card:ℕ):ℝ) < ε*k := by
  obtain ⟨N,after⟩ := eventually_atTop.mp (Density.missing_fraction.eventually (gt_mem_nhds he))
  obtain ⟨c,d,pos,dv,force⟩ := simultaneous (Finset.range length) (fun _ => 1)
    (fun j => j) (fun _ => h) (by intros;decide) a m hm
  let b := d*(start+N+1)+c
  have le : start+N+1 ≤ b := by
    have := Nat.mul_le_mul_right (start+N+1) (show 1 ≤ d from pos)
    unfold b
    omega
  refine ⟨b,d,by omega,pos,dv,?_⟩
  intro n
  have eq : b+d*n ≡ c [MOD d] := by
    rw [Nat.ModEq,Nat.add_mul_mod_self_left]
    exact Nat.ModEq.modulus_mul_add
  obtain ⟨base,paid⟩ := force _ eq
  refine ⟨base,?_⟩
  intro j hj
  dsimp only
  have lower := paid j (Finset.mem_range.mpr hj)
  rw [one_mul] at lower
  have large : 0 < ((b+d*n+j:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < b+d*n+j)
  exact ⟨lower,(div_lt_iff₀ large).mp (after _ (by omega))⟩

end Stripes.Intervals
