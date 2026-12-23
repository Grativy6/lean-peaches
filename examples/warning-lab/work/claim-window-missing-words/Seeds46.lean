import Endless

namespace Window.Missing
open Window.K Window.Samples Window.Warning

set_option maxHeartbeats 35000000
set_option maxRecDepth 26000

def seeds46 : List Seed := [
  (11,11),
  (12,11),
  (14,12),
  (15,8),
  (16,8),
  (17,9),
  (18,10),
  (19,10),
  (20,10),
  (21,12),
  (22,11),
  (23,9),
  (24,9),
  (25,10),
  (26,12),
  (27,10),
  (28,10),
  (29,15),
  (30,11),
  (31,8),
  (32,8),
  (33,9),
  (34,10),
  (35,12),
  (36,11),
  (37,16),
  (38,12),
  (39,10),
  (40,10),
  (41,11),
  (42,14),
  (43,11),
  (44,11),
  (45,14),
  (46,12),
  (93,15),
  (646,12),
  (805,16),
  (1031,10),
  (2056,10),
  (3427,12),
  (4109,14),
  (6153,11),
  (6596,11)]

def front46 : List ℕ := [7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,93,293,355,452,541,549,605,646,805]

theorem verified46 : seeds46.all (valid 46 5 8)=true := by decide +kernel
theorem sieve46 : first 46 5 5 11=front46 := by decide +kernel
theorem matches46 :
    (front46.map (fun i => i%2^9)).toFinset=proj seeds46 9 := by decide +kernel

theorem count46 : (proj seeds46 9).card=44 ∧ (proj seeds46 8).card=43 ∧
    (proj seeds46 13).card=44 ∧ 10∉proj seeds46 9 := by decide +kernel

theorem extra46 : 2^10 ∣ ways 10 46 := by
  have h : 2^10 ∣ (along 10 46).2 := by decide +kernel
  rw [along_exact] at h
  exact h

theorem front_check46 (n : ℕ) (h : 2^11 ∣ ways n 46) :
    n%2^10∈front46 := by
  rw [←sieve46]
  exact listed (by decide) (by decide) h

theorem at46 {d : ℕ} (lo : 11≤d) (N : ℕ) :
    support 46 9 d N=proj seeds46 9 :=
  combine (by decide) verified46 front_check46 matches46 (by decide) (by decide) lo N

end Window.Missing
