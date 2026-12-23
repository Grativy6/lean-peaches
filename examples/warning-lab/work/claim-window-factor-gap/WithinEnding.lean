import TwinDials
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {n u v s t : ℕ}

theorem repeats323 (h : u≡v [MOD 323]) : reject u=reject v := by
  have a : u%17=v%17 := h.of_dvd (by decide : 17∣323)
  have b : u%19=v%19 := h.of_dvd (by decide : 19∣323)
  simp only [reject,lastDial,a,b]
  rfl

def batch : ℕ → ℕ
  | 0 => 0
  | m+1 => batch m + reject m

theorem batch_eq (m : ℕ) : (∑ i ∈ range m,reject i)=batch m := by
  induction m with
  | zero => simp [batch]
  | succ m ih => rw [sum_range_succ,ih,batch]

set_option maxRecDepth 6000

theorem direct_160 : (∑ i ∈ range 323,reject i)=160 := by
  rw [batch_eq];decide +kernel

theorem permutes (n s : ℕ) (unit : Nat.Coprime 323 s) :
    (range 323).image (fun i => (n+s*i)%323) = range 323 := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  have inj : Set.InjOn (fun i => (n+s*i)%323) ↑(range 323) := by
    intro x hx y hy e
    exact (Nat.ModEq.cancel_left_of_coprime unit
      (Nat.ModEq.add_left_cancel' n e)).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  rw [card_image_of_injOn inj]

theorem every_ending (n s : ℕ) (unit : Nat.Coprime 323 s) :
    (∑ i ∈ range 323,reject (n+s*i))=160 := by
  have inj : Set.InjOn (fun i => (n+s*i)%323) ↑(range 323) :=
    card_image_iff.mp (by rw [permutes n s unit])
  calc
    _ = ∑ i ∈ range 323,reject ((n+s*i)%323) := sum_congr rfl fun i _ =>
      repeats323 (Nat.mod_modEq _ _).symm
    _ = _ := by rw [←sum_image inj,permutes n s unit,direct_160]

theorem low_bits (n w : ℕ) :
    (∑ i ∈ range 323,reject (n+2^w*i))=160 :=
  every_ending n _ ((by decide : Nat.Coprime 323 2).pow_right _)

theorem compatible_count (n w : ℕ) :
    ((range 323).filter (fun i => reject (n+2^w*i)=0)).card=163 := by
  rw [card_filter]
  have tot : (∑ i ∈ range 323, ((if reject (n+2^w*i)=0 then 1 else 0)+reject (n+2^w*i)))=323 := by
    have single (x : ℕ) : (if reject x=0 then 1 else 0)+reject x=1 := by
      unfold reject;split <;> decide
    simp only [single,sum_const,card_range,smul_eq_mul,mul_one]
  rw [sum_add_distrib,low_bits] at tot
  omega

end Window.FactorGap
