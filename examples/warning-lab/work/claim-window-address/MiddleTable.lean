import Thresholds
namespace Window.Address
open Window.Samples Window.K Window.Warning

-- Two counts per 9-bit prefix suffice for a necessary condition
-- on the 11 low count bits, without a 32,768-entry search.
def possible (i : ℕ) :=
  let x := (along i 18).2
  let y := (along (i+512) 18).2
  decide (Nat.gcd 2048 (y-x) ∣ x)

def short := (List.range 512).filter possible

theorem survives {n : ℕ} (ok : 2^11 ∣ ways n 18) : n%512 ∈ short := by
  let r := n%512
  let u := n/512
  have e : r+stride 4 5*u=n := Nat.mod_add_div _ 512
  have h := two_readings 4 5 18 r u (by decide)
  have target := (h.dvd_iff (by decide : 2^11 ∣ 2^(2*5+2))).mpr (e.symm ▸ ok)
  have cd := dvd_trans (Nat.gcd_dvd_left 2048 (Window.Samples.slope 18 r 512)) target
  have fee := dvd_mul_of_dvd_right (Nat.gcd_dvd_right 2048 (Window.Samples.slope 18 r 512)) u
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  simp only [possible,along_exact,decide_eq_true_eq]
  exact (Nat.dvd_add_left fee).mp cd

-- Three short lookup tables for two different questions.
def rowTable := short.map (fun n => (seen 9 11 8 n,n))
def smallTable := short.map (fun n => (seen 9 11 5 n,n%128))
def parityTable := (slots 8 4 7).map (fun n => (seen 8 30 6 n,n%2))

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

theorem eighteen_entries : short=[6,7,8,9,10,11,12,13,14,15,16,17,18,37,260,387,410,421] :=
  by decide +kernel

theorem full : consistent rowTable=true := by rw [rowTable,eighteen_entries];decide +kernel
theorem small : consistent smallTable=true := by rw [smallTable,eighteen_entries];decide +kernel
theorem parity : consistent parityTable=true := by decide +kernel

theorem nine {n : ℕ} (ok : 2^11 ∣ ways n 18) :
    consult rowTable (seen 9 11 8 n) = some (n%512) := by
  have e : seen 9 11 8 (n%512)=seen 9 11 8 n := by
    apply digit_address resolves18
    exact Nat.mod_mod_of_dvd _ (by decide)
  have h : (seen 9 11 8 n,n%512)∈rowTable :=
    List.mem_map.mpr ⟨_,survives ok,Prod.ext e rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp full _ h)

theorem seven {n : ℕ} (ok : 2^11 ∣ ways n 18) :
    consult smallTable (seen 9 11 5 n) = some (n%128) := by
  have e : seen 9 11 5 (n%512)=seen 9 11 5 n :=
    digit_address resolves18 (Nat.mod_mod_of_dvd _ (by decide))
  have h : (seen 9 11 5 n,n%128)∈smallTable :=
    List.mem_map.mpr ⟨_,survives ok,Prod.ext e (Nat.mod_mod_of_dvd _ (by decide))⟩
  exact of_decide_eq_true (List.all_eq_true.mp small _ h)

theorem one {n : ℕ} (ok : 2^7 ∣ ways n 16) :
    consult parityTable (seen 8 30 6 n)=some (n%2) := by
  have h : n%2048 ∈ slots 8 4 7 := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    rw [along_exact,decide_eq_true_eq]
    exact (fixed_count (k:=16) (q:=4) (c:=7) (by decide) (Nat.mod_mod _ _)).mpr ok
  have e : seen 8 30 6 (n%2048)=seen 8 30 6 n :=
    digit_address resolves16 (Nat.mod_mod_of_dvd _ (by decide))
  have r : (seen 8 30 6 n,n%2)∈parityTable :=
    List.mem_map.mpr ⟨_,h,Prod.ext e (Nat.mod_mod_of_dvd _ (by decide))⟩
  exact of_decide_eq_true (List.all_eq_true.mp parity _ r)

end Window.Address
