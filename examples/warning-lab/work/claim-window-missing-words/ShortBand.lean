import Seeds14
import Seeds46

namespace Window.Missing
open Window.K Window.Warning Window.Samples Finset

variable {d : ℕ}

theorem at14_long (lo : 12≤d) (N : ℕ) :
    support 14 8 d N=proj seeds14 8 :=
  combine (by decide) verified14 front_check14 (by decide +kernel) le_rfl le_rfl lo N

-- Keep the earlier coarse sieve as a separate, reusable calculation.
def refine46 (j c : ℕ) := narrow 46 5 (5+j) c 5 j front46

theorem later46 {n c j : ℕ} (prev : 11≤c) (afford : c≤2*(5+j)+2)
    (h : 2^c ∣ ways n 46) : n%2^(5+(5+j))∈refine46 j c :=
  still_listed (b:=5) rfl (by decide) afford
    (front_check46 _ (dvd_trans (Nat.pow_dvd_pow _ prev) h)) h

theorem carry46 {c j L : ℕ} (prev : 11≤c) (afford : c≤2*(5+j)+2)
    (low : L≤5+(5+j)) (lim : L≤13)
    (eq : ((refine46 j c).map (fun i => i%2^L)).toFinset=proj seeds46 L)
    (lo : c≤d) (N : ℕ) : support 46 L d N=proj seeds46 L :=
  combine (by decide) verified46 (fun _ h => later46 prev afford h) eq low lim lo N

set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem width10 (lo : 13≤d) (N : ℕ) :
    support 46 10 d N=proj seeds46 10 :=
  carry46 (j:=1) (by decide : 11≤13) (by decide) (by decide) (by decide)
    (by decide +kernel) lo N

theorem width11 (lo : 14≤d) (N : ℕ) :
    support 46 11 d N=proj seeds46 11 :=
  carry46 (j:=1) (by decide : 11≤14) (by decide) (by decide) (by decide)
    (by decide +kernel) lo N

theorem width12 (lo : 15≤d) (N : ℕ) :
    support 46 12 d N=proj seeds46 12 :=
  carry46 (j:=2) (by decide : 11≤15) (by decide) (by decide) (by decide)
    (by decide +kernel) lo N

theorem width13 (lo : 16≤d) (N : ℕ) :
    support 46 13 d N=proj seeds46 13 :=
  carry46 (j:=3) (by decide : 11≤16) (by decide) (by decide) (by decide)
    (by decide +kernel) lo N

theorem upper14 : seeds14.all (fun z => decide (z.2≤9))=true := by decide +kernel
theorem upper46 : seeds46.all (fun z => decide (z.2≤16))=true := by decide +kernel

theorem small46 : (proj seeds46 10).card=44 ∧ (proj seeds46 11).card=44 ∧
    (proj seeds46 12).card=44 := by decide +kernel

-- Witnesses immediately before stabilization. All can be translated
-- by integer multiples of a long period, even the small one at 37.
theorem pair46 : 2^15 ∣ ways 37 46 ∧ 2^12 ∣ ways 549 46 ∧ 2^13 ∣ ways 1061 46 ∧
    2^14 ∣ ways 2085 46 ∧ 2^15 ∣ ways 4133 46 := by
  have h : 2^15 ∣ (along 37 46).2 ∧ 2^12 ∣ (along 549 46).2 ∧
      2^13 ∣ (along 1061 46).2 ∧ 2^14 ∣ (along 2085 46).2 ∧
      2^15 ∣ (along 4133 46).2 := by decide +kernel
  simpa only [along_exact] using h

end Window.Missing
