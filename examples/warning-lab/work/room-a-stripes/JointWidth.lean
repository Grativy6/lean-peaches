import StrideCounts
import SameLosses

noncomputable section
namespace Stripes.Stride
open Finset Slide Mass Phase Filter Topology

def tallest (s : Finset ℕ) (m : ℕ) := (insert 0 s).sup (fun b => reserve b m)
def span (s : Finset ℕ) (m : ℕ) := m-(8*tallest s m+Density.bits m)
def Test (s : Finset ℕ) (m : ℕ) := tallest s m ^2 < m

variable {s : Finset ℕ} {b m t : ℕ}

theorem each (hb : b ∈ s) (m : ℕ) : reserve b m ≤ tallest s m :=
  Finset.le_sup (f:=fun b => reserve b m) (mem_insert_of_mem hb)

theorem works (s : Finset ℕ) : ∀ᶠ m : ℕ in atTop, Test s m := by
  have all : ∀ᶠ m : ℕ in atTop, ∀ b ∈ insert 0 s, reserve b m ^2 < m :=
    (eventually_all_finset (insert 0 s)).mpr fun b _ => eventually_room b
  filter_upwards [all] with m ok
  obtain ⟨b,hb,eq⟩ := exists_mem_eq_sup (insert 0 s) (insert_nonempty _ _) (fun b => reserve b m)
  rw [Test,tallest,eq]
  exact ok b hb

theorem depth (check : Test s m) (hb : b ∈ s) : reserve b m ^2 < m :=
  (Nat.pow_le_pow_left (each hb m) 2).trans_lt check

theorem cut (check : Test s m) :
    Density.bits m ≤ span s m ∧ span s m+Density.bits m+8*tallest s m=m := by
  obtain ⟨b,_,eq⟩ := exists_mem_eq_sup (insert 0 s) (insert_nonempty _ _) (fun b => reserve b m)
  rw [Test,tallest,eq] at check
  rw [span,tallest,eq]
  exact broad_fit check

theorem same_front (check : Test s m) (hb : b ∈ s) (t : ℕ)
    (same : deficit (row b m t)=deficit b) : SameLosses (row b m t) b := by
  have below : horizon b ≤ reserve b m := by
    have := Nat.mul_le_mul_right (horizon b) (show 1 ≤ b+1 by omega)
    unfold reserve fee
    omega
  have cap : Density.tri (horizon b) ≤ horizon b^2 := by
    have pos : 1 ≤ horizon b := Nat.succ_pos _
    have : horizon b*(horizon b+1) ≤ 2*horizon b^2 := by nlinarith
    unfold Density.tri
    omega
  have enough := cap.trans ((Nat.pow_le_pow_left below 2).trans (depth check hb).le)
  exact same_sites enough (by rw [row,Nat.add_mul_mod_self_left]) same

def priceFactor (s : Finset ℕ) :=
  (insert 0 s).sup (fun b => fee b+(b+3)*(extra b+1))

theorem cap (s : Finset ℕ) (m : ℕ) :
    tallest s m ≤ priceFactor s * Density.bits m := by
  apply Finset.sup_le
  intro b hb
  exact (reserve_bound b m).trans (Nat.mul_le_mul_right _
    (Finset.le_sup (f:=fun b => fee b+(b+3)*(extra b+1)) hb))

theorem log_cost (s : Finset ℕ) (m : ℕ) :
    m-span s m ≤ (8*priceFactor s+1)*Density.bits m := by
  rw [span,add_mul,one_mul,mul_assoc]
  have := cap s m
  omega

theorem all_bits (s : Finset ℕ) :
    Tendsto (fun m : ℕ => (span s m:ℝ)/m) atTop (𝓝 1) := by
  let C := 8*priceFactor s+1
  have rate : Tendsto (fun m : ℕ => (C:ℝ)*((Density.bits m:ℝ)/m)) atTop (𝓝 0) := by
    simpa using (Density.power_over_input 1).const_mul (C:ℝ)
  have slow : Tendsto (fun m : ℕ => ((m-span s m:ℕ):ℝ)/m) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) ?_ rate
    intro m
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast log_cost s m) (by positivity)
  have limit : Tendsto (fun m : ℕ => 1-((m-span s m:ℕ):ℝ)/m) atTop (𝓝 1) := by
    simpa using slow.const_sub 1
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m pos
  rw [Nat.cast_sub (by unfold span;omega : span s m ≤ m),sub_div,div_self (by positivity :
    (m:ℝ) ≠ 0)]
  ring

end Stripes.Stride
