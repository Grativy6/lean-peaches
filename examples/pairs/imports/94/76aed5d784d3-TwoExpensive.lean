import GroupCharge
noncomputable section
namespace Budget137
open Window.Addresses Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

def number (s : Finset ℕ) (b : ℕ) :=
  ∑ i∈s, if request s 134 i=b then 1 else 0

theorem frequency (b : ℕ) (s : Finset ℕ) (h : Valid s) : number s b=number short137 b := by
  obtain ⟨g,same⟩ := record_shape h.normal short_complete.normal short_complete.present
  exact same.total (fun r d => if r+d-134=b then 1 else 0)

theorem census : number short137 0=32 ∧ number short137 13=2 := by decide +kernel

theorem twins : 98∈short137 ∧ 2146∈short137 ∧
    request short137 134 98=13 ∧ request short137 134 2146=13 ∧
    radius short137 98=12 ∧ radius short137 2146=12 := by decide +kernel

def Rival (s : Finset ℕ) (t : ℕ → ℕ) (i : ℕ) :=
  ∃ P f, Model 137 P f ∧ Agrees 137 s t f ∧
    ∀ n, n ≡ i [MOD 2^radius s i] → ¬2^13∣f n

theorem rival (s : Finset ℕ) (t : ℕ → ℕ) (i : ℕ)
    (h : Valid s) (hi : i∈s) (less : t i<request s 134 i) : Rival s t i := by
  obtain ⟨P,f,hf,yes,no⟩ := lift_change h hi less
  refine ⟨P,f,hf,yes,?_⟩
  intro n hn hit
  apply no n hn
  have top := Nat.sub_le_sub_right (to_top hi) 134
  exact dvd_trans (Nat.pow_dvd_pow 2 (top.trans (other_plan h).2.2.1.le)) hit

theorem at_seven (d : ℕ) : total d ≤ 351 ↔ 7≤d := by
  by_cases big : 7≤d
  · obtain ⟨e,rfl⟩ : ∃ e, d=e+7 := ⟨d-7,by omega⟩
    exact ⟨fun _ => big,fun _ => Nat.le_refl _⟩
  interval_cases d <;> decide

end Budget137
