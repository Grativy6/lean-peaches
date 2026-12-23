import BlankPlaces
import ShortTable
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k a w m : ℕ}

theorem blanks_le (m r : ℕ) : blanks m r≤m :=
  (card_filter_le _ _).trans_eq (card_range m)

theorem blanks_power (m : ℕ) : blanks m (2^m) = m := by
  have exactSet : (range m).filter (fun i => (2^m:ℕ).testBit i=false)=range m := by
    apply filter_true_of_mem
    intro i hi
    exact Nat.testBit_two_pow_of_ne (Nat.ne_of_gt (mem_range.mp hi))
  rw [blanks,exactSet,card_range]

theorem all_free_iff (H : Meter k a w s) :
    billBits s w=0 ↔ ∃ m : ℕ, k=2^m := by
  have e : billBits s w=0 ↔ (freeSet s w).card=s.card := by
    rw [freeSet,card_filter_eq_iff,billBits,Finset.sum_eq_zero_iff]
    rfl
  rw [e,free_count H,H.size]
  constructor
  · intro h
    have le := Nat.pow_le_pow_right (by decide : 0<2) (blanks_le k.log2 k)
    rw [h] at le
    exact ⟨_,le.antisymm (lower H)⟩
  · rintro ⟨m,rfl⟩
    rw [Nat.log2_two_pow,blanks_power]

def wideRows (m : ℕ) := (range (2^m)).image
  (fun i => Lift.rebuild m ((2^m)*m) i 0)

theorem rebuild_low (m b i : ℕ) (hi : i<2^m) :
    Lift.rebuild m b i 0 % 2^m=i := by
  rw [Lift.rebuild,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem wide_size (m : ℕ) : (wideRows m).card=2^m := by
  unfold wideRows
  rw [Finset.card_image_of_injOn,card_range]
  intro i hi j hj h
  have e := congrArg (fun n => n%2^m) h
  simpa only [rebuild_low _ _ _ (mem_range.mp hi),rebuild_low _ _ _ (mem_range.mp hj)] using e

theorem wide_radius {i : ℕ} (hi : i∈wideRows m) : radius (wideRows m) i≤m := by
  rw [radius_iff]
  intro j hj same
  obtain ⟨ne,p⟩ := mem_erase.mp hj
  obtain ⟨a,A,rfl⟩ := mem_image.mp hi
  obtain ⟨b,B,rfl⟩ := mem_image.mp p
  rw [Nat.ModEq,rebuild_low _ _ _ (mem_range.mp A),rebuild_low _ _ _ (mem_range.mp B)] at same
  exact ne (by rw [same])

theorem wide_cost {i : ℕ} (hi : i∈wideRows m) :
    rent (wideRows m) i+radius (wideRows m) i≤2^m*m := by
  have sum : rent (wideRows m) i ≤ ∑ _j∈(wideRows m).erase i, m :=
    Finset.sum_le_sum fun _ hj => (Nat.le_succ _).trans (reach (wide_radius hi) hj)
  rw [Finset.sum_const,smul_eq_mul,card_erase_of_mem hi,wide_size] at sum
  exact (Nat.add_le_add sum (wide_radius hi)).trans_eq
    (by rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.two_pow_pos _)])

end Window.Addresses
