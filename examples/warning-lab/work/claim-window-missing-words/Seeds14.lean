import Endless

namespace Window.Missing
open Window.K Window.Samples Window.Warning

set_option maxHeartbeats 35000000
set_option maxRecDepth 26000

def seeds14 : List Seed := [
  (7,5),
  (8,5),
  (9,6),
  (11,6),
  (12,6),
  (13,9),
  (14,7),
  (29,9),
  (37,8),
  (99,6),
  (134,7),
  (196,6)]

def front14 : List ℕ := [7,8,9,11,12,13,14,29,37,99,134,196]

theorem verified14 : seeds14.all (valid 14 3 5)=true := by decide +kernel
theorem sieve14 : first 14 3 5 12=front14 := by decide +kernel
theorem matches14 :
    (front14.map (fun i => i%2^5)).toFinset=proj seeds14 5 := by decide +kernel

theorem count14 : (proj seeds14 5).card=12 ∧ (proj seeds14 4).card=11 ∧
    (proj seeds14 8).card=12 ∧ 10∉proj seeds14 5 := by decide +kernel

theorem extra14 : 2^11 ∣ ways 138 14 := by
  have h : 2^11 ∣ (along 138 14).2 := by decide +kernel
  rw [along_exact] at h
  exact h

theorem front_check14 (n : ℕ) (h : 2^12 ∣ ways n 14) :
    n%2^8∈front14 := by
  rw [←sieve14]
  exact listed (by decide) (by decide) h

theorem at14 {d : ℕ} (lo : 12≤d) (N : ℕ) :
    support 14 5 d N=proj seeds14 5 :=
  combine (by decide) verified14 front_check14 matches14 (by decide) (by decide) lo N

end Window.Missing
