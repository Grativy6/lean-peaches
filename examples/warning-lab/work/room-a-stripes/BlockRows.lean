import StripeRoots

namespace Stripes.Longest
open Window.Roots

/-- Starting residue modulo 2^14 to first start. Zero marks an
    excluded residue. These are proposals until both directions hold. -/
def firstAt (r : ℕ) :=
  if r=2095 then 34863 else if r=6063 then 6063 else
  if r=10287 then 223279 else if r=12207 then 12207 else
  if r=12335 then 12335 else if r=14255 then 178095 else 0

def extraRows : List Row := [
  ⟨4046,14,1930,11,23,36,36,36⟩,
  ⟨4174,14,1162,11,23,36,36,36⟩,
  ⟨6222,13,138,10,21,32,33,32⟩,
  ⟨8142,13,906,10,21,32,32,33⟩,
  ⟨2126,16,2186,12,26,43,43,43⟩,
  ⟨18510,15,138,11,24,37,37,38⟩,
  ⟨10318,15,138,11,24,37,38,37⟩,
  ⟨26702,17,138,12,27,43,43,44⟩,
  ⟨59470,17,138,12,27,43,44,43⟩,
  ⟨92238,19,4234,13,30,48,48,49⟩,
  ⟨125006,18,138,13,29,46,46,46⟩,
  ⟨14286,17,2954,12,27,43,44,43⟩,
  ⟨30670,15,906,11,24,37,37,38⟩,
  ⟨47054,18,7050,13,29,46,46,46⟩,
  ⟨79822,19,2954,13,30,48,48,49⟩,
  ⟨112590,17,2954,12,27,43,43,44⟩]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 18000 in
theorem extra_valid : extraRows.all Row.valid := by decide +kernel

def warned (e k : ℕ) := (table++extraRows).any fun t =>
  decide (t.bits ≤ e) && k%2^t.bits==t.b

def reject (e s : ℕ) := warned e (s+12) || warned e (s+31)

theorem stable_warning {k k' e : ℕ} (ok : warned e k) (same : k ≡ k' [MOD 2^e]) :
    (places k').card+2 ≤ k' := by
  obtain ⟨t,mem,pass⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at pass
  have valid : t.valid := (List.mem_append.mp mem).elim (List.all_eq_true.mp all_valid t)
    (List.all_eq_true.mp extra_valid t)
  simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have smaller : k' ≡ k [MOD 2^t.bits] := same.symm.of_dvd (pow_dvd_pow _ pass.1)
  have residue : k'%2^t.bits=t.b := (show k'%2^t.bits=k%2^t.bits from smaller).trans pass.2
  exact places_of_gap ((lost_at (class_split valid.2 residue)).trans (along _ _ _ valid.1))

theorem rejected {s t e : ℕ} (ok : reject e s) (same : s ≡ t [MOD 2^e]) :
    (places (t+12)).card+2 ≤ t+12 ∨ (places (t+31)).card+2 ≤ t+31 := by
  rw [reject,Bool.or_eq_true] at ok
  exact ok.imp (fun test => stable_warning test (same.add_right _))
    (fun test => stable_warning test (same.add_right _))

set_option maxHeartbeats 15000000
set_option maxRecDepth 25000

theorem remaining : ∀ i : Fin 128, let r := 47+128*i.val
    0 < firstAt r ∨ reject 14 r=true := by decide +kernel

theorem minimum_test : ∀ i : Fin 128, let r := 47+128*i.val
    firstAt r ≤ 14*16384 ∧ ∀ n : Fin 14, let s := r+16384*n.val
      firstAt r ≤ s ∨ reject 19 s=true := by decide +kernel

end Stripes.Longest
