import WhatMustTravel
import ThirteenZeros
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k a w B m : ℕ} {t : ℕ → ℕ}

theorem sum_price (H : Meter k a w s) (late : stopAt s w≤B) :
    (∃ f, (∑ i∈s, f i)≤m ∧ Supported k s f B) ↔ billBits s w≤m := by
  constructor
  · rintro ⟨f,h,paid⟩
    exact (sum_le_sum ((counts_price H late).mp paid)).trans h
  · exact fun low => ⟨request s w,low,(counts_price H late).mpr (fun _ _ => le_rfl)⟩

theorem uniform_price (H : Meter k a w s) (late : stopAt s w≤B) :
    Supported k s (fun _ => m) B ↔ stopAt s w≤m := by
  rw [counts_price H late]
  constructor
  · intro h
    have e : threshold s ≤ m+w := Finset.sup_le fun i hi => by
      have q := h i hi
      unfold request at q
      omega
    unfold stopAt;omega
  · exact fun h i hi => (Nat.sub_le_sub_right (to_top hi) _).trans h

theorem exact_351 (B m : ℕ) (later : 13≤B) :
    (∃ f, (∑ i∈short137, f i)≤m ∧ Supported 137 short137 f B) ↔ 351≤m := by
  have h : stopAt short137 134 ≤ B := short_start.trans_le later
  rw [sum_price short_complete h,short_numbers.2.2.2.1]

theorem exact_flat (B m : ℕ) (later : 13≤B) :
    Supported 137 short137 (fun _ => m) B ↔ 13≤m := by
  have h : stopAt short137 134 ≤ B := short_start.trans_le later
  rw [uniform_price short_complete h,short_start]

theorem exact_plan (B : ℕ) (later : 13≤B) :
    Supported 137 short137 (request short137 134) B ∧
    (∑ i∈short137, request short137 134 i)=351 ∧
    (∑ _i∈short137, (13:ℕ))=1781 := by
  have h : stopAt short137 134 ≤ B := short_start.trans_le later
  refine ⟨(counts_price short_complete h).mpr (fun _ _ => le_rfl),short_numbers.2.2.2.1,?_⟩
  rw [Finset.sum_const,short_numbers.1,smul_eq_mul]

theorem missed_slot {i : ℕ} (hi : i∈short137) (gap : t i<request short137 134 i) :
    ∃ (P : R[X]) (f : ℕ → ℕ), Model 137 P f ∧ Agrees 137 short137 t f ∧
      ∀ n : ℕ, n≡i [MOD 2^radius short137 i] → ¬2^13∣f n := by
  obtain ⟨P,f,model,h,no⟩ := lift_change short_complete hi gap
  refine ⟨P,f,model,h,fun n hn h13 => no n hn ?_⟩
  exact dvd_trans (Nat.pow_dvd_pow _ ((Nat.sub_le_sub_right (to_top hi) 134).trans short_start.le)) h13

end Window.Addresses
