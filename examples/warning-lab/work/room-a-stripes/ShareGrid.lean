import ShareControls
import SideRows
import NewFractions

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Reentry

def side := lanes ++ cells.map tag
def modulus : ℕ := 2^83
def assured : ℕ := 598566371486443418719064

set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fit : side.all clean := by decide +kernel

theorem no_overlap : apart side := by decide +kernel

theorem value : amount side=19289416254433605836784 := by decide +kernel

theorem sound : ∀ u ∈ side, Good u := by
  intro u hu
  rcases List.mem_append.mp hu with h|h
  · exact all_lanes u h
  obtain ⟨z,inside,rfl⟩ := List.mem_map.mp h
  have good := List.all_eq_true.mp fit _ hu
  rw [clean,decide_eq_true_eq] at good
  exact row_good z (List.all_eq_true.mp cells_valid _ inside) ⟨good.2.2.1,good.2.1⟩

theorem outside (h : ∃ z ∈ side, k%2^z.e=z.b) : k%32≠14 ∧ k%32≠27 := by
  obtain ⟨z,mem,rem⟩ := h
  have good := List.all_eq_true.mp fit _ mem
  rw [clean,decide_eq_true_eq] at good
  have low : k%32=z.b%32 := by
    rw [← Nat.mod_mod_of_dvd k (show 32 ∣ 2^z.e from pow_dvd_pow 2 good.1),rem]
  rw [low]
  exact good.2.2.2

def stripes := grid14 ∪ grid27

theorem stripes_count : stripes.card=579276955232009812882280 := by
  have distinct : Disjoint grid14 grid27 := by
    apply disjoint_left.mpr
    intro i l r
    have small := low14.1.small i l
    have a := (low14.1.sound i (by rw [Nat.mod_eq_of_lt small];exact l)).1
    have b := (low27.1.sound i (by rw [Nat.mod_eq_of_lt small];exact r)).1
    omega
  rw [stripes,card_union_of_disjoint distinct]
  have := low14.2
  have := low27.2
  omega

theorem stripe_bound (h : k ∈ stripes) : k < modulus :=
  (mem_union.mp h).elim (low14.1.small _) (low27.1.small _)

theorem stripe_hit (h : k%modulus ∈ stripes) :
    (k%32=14 ∨ k%32=27) ∧ (places k).card+2 ≤ k := by
  rcases mem_union.mp h with l|r
  · obtain ⟨eq,paid⟩ := low14.1.sound k l
    exact ⟨Or.inl eq,paid⟩
  obtain ⟨eq,paid⟩ := low27.1.sound k r
  exact ⟨Or.inr eq,paid⟩

/-- The condition on the main stripes lets a further proof use
    the precise exceptions, without assuming any global upper bound. -/
structure Grid (S : Finset ℕ) : Prop where
  amount : S.card=assured
  small : ∀ k ∈ S, k < modulus
  missing : ∀ k, k%modulus ∈ S → (places k).card+2 ≤ k
  restrict : ∀ k, k%modulus ∈ S → k%32=14 ∨ k%32=27 → k%modulus ∈ stripes

theorem grid : ∃ S, Grid S := by
  obtain ⟨T,qty,small,paid⟩ := pack sound no_overlap
  have apart : Disjoint stripes T := by
    apply disjoint_left.mpr
    intro i a b
    have low := small i b
    have high := (stripe_hit (k:=i) (by rw [modulus,Nat.mod_eq_of_lt low];exact a)).1
    have := outside (paid i (by rw [Nat.mod_eq_of_lt low];exact b)).2
    omega
  refine ⟨stripes ∪ T,⟨?_,?_,?_,?_⟩⟩
  · rw [card_union_of_disjoint apart,stripes_count,qty,value]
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

end Stripes.Share
