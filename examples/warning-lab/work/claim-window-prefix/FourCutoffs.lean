import StartingPoint
import NearMisses
import Watch107
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Hundred
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 32768
variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}

theorem period97 : Nat.lcmUpto 97=M97 := by decide +kernel

theorem more97 : From 12611 base96 M97 :=
  panel_step (f:=97) (by decide) (by decide) (by decide) legal97 (by decide +kernel)
    (by decide +kernel) blocks97

theorem full97 : Forces 12611 M97 :=
  via (upper at96 (by decide)) more97

theorem tail97 : legal 16 family97.tail := by
  intro v h
  exact legal97 v (List.mem_of_mem_tail h)

theorem left97 (pass : Fits 12610 16 n b) (low : original (b%base96)) :
    original (b%M97) ∨ b%M97=gap97 := by
  have keep := panels (m:=M97) tail97 (by decide +kernel) (by decide +kernel) pass
  have all : rejectsExcept base96 97 (allSee family97.tail) [gap97]=true := by decide +kernel
  simpa only [List.mem_singleton] using
    candidates (m:=base96) (f:=97) (N:=M97) (test:=allSee family97.tail)
      (by decide) (by decide) (by decide) low keep all

theorem closed97 : 2^(gap97%card12611.d)%12611=771 ∧
    ink12611.testBit 771=false := by decide +kernel

theorem at_price97 : Forces Q M97 ↔ 12611≤Q :=
  price (q:=12610) full97 short97

theorem period101 : Nat.lcmUpto 101=M101 := by decide +kernel

theorem more101 : From 11717 M97 M101 :=
  panel_step (f:=101) (by decide) (by decide) (by decide) legal101 (by decide +kernel)
    (by decide +kernel) blocks101

theorem full101 : Forces 12611 M101 :=
  via (upper full97 (by decide)) (fun _ _ h => more101 (fits_mono h (by decide)))

theorem tail101 : legal 16 family101.tail := by
  intro v h
  exact legal101 v (List.mem_of_mem_tail h)

theorem left101 (pass : Fits 11716 16 n b) (low : original (b%M97)) :
    original (b%M101) ∨ b%M101=gap101 := by
  have keep := panels (m:=M101) tail101 (by decide +kernel) (by decide +kernel) pass
  have all : rejectsExcept M97 101 (allSee family101.tail) [gap101]=true := by decide +kernel
  simpa only [List.mem_singleton] using
    candidates (m:=M97) (f:=101) (N:=M101) (test:=allSee family101.tail)
      (by decide) (by decide) (by decide) low keep all

theorem closed101 : 2^(gap101%card11717.d)%11717=8657 ∧
    ink11717.testBit 8657=false := by decide +kernel

theorem at_price101 : Forces Q M101 ↔ 12611≤Q :=
  price (q:=12610) full101 (fun h => short97 (smaller h (by decide) (by decide)))

theorem period103 : Nat.lcmUpto 103=M103 := by decide +kernel

theorem more103 : From 15451 M101 M103 :=
  panel_step (f:=103) (by decide) (by decide) (by decide) legal103 (by decide +kernel)
    (by decide +kernel) blocks103

theorem full103 : Forces 15451 M103 :=
  via (upper full101 (by decide)) more103

theorem tail103 : legal 16 family103.tail := by
  intro v h
  exact legal103 v (List.mem_of_mem_tail h)

theorem left103 (pass : Fits 15450 16 n b) (low : original (b%M101)) :
    original (b%M103) ∨ b%M103=gap103 := by
  have keep := panels (m:=M103) tail103 (by decide +kernel) (by decide +kernel) pass
  have all : rejectsExcept M101 103 (allSee family103.tail) [gap103]=true := by decide +kernel
  simpa only [List.mem_singleton] using
    candidates (m:=M101) (f:=103) (N:=M103) (test:=allSee family103.tail)
      (by decide) (by decide) (by decide) low keep all

theorem closed103 : 2^(gap103%card15451.d)%15451=9184 ∧
    ink15451.testBit 9184=false := by decide +kernel

theorem at_price103 : Forces Q M103 ↔ 15451≤Q :=
  price (q:=15450) full103 short103

theorem period107 : Nat.lcmUpto 107=M107 := by decide +kernel

theorem more107 : From 17977 M103 M107 :=
  panel_step (f:=107) (by decide) (by decide) (by decide) legal107 (by decide +kernel)
    (by decide +kernel) blocks107

theorem full107 : Forces 17977 M107 :=
  via (upper full103 (by decide)) more107

theorem tail107 : legal 16 family107.tail := by
  intro v h
  exact legal107 v (List.mem_of_mem_tail h)

theorem left107 (pass : Fits 17976 16 n b) (low : original (b%M103)) :
    original (b%M107) ∨ b%M107=gap107 := by
  have keep := panels (m:=M107) tail107 (by decide +kernel) (by decide +kernel) pass
  have all : rejectsExcept M103 107 (allSee family107.tail) [gap107]=true := by decide +kernel
  simpa only [List.mem_singleton] using
    candidates (m:=M103) (f:=107) (N:=M107) (test:=allSee family107.tail)
      (by decide) (by decide) (by decide) low keep all

theorem closed107 : 2^(gap107%card17977.d)%17977=2435 ∧
    ink17977.testBit 2435=false := by decide +kernel

theorem at_price107 : Forces Q M107 ↔ 17977≤Q :=
  price (q:=17976) full107 short107

theorem conditional101 : From Q M97 M101 ↔ 11717≤Q := by
  constructor
  · intro h
    by_contra! below
    obtain ⟨n,b,fit,hh⟩ := real_label missing101
    have small : original (b%M97) := by
      have dv : M97∣M101 := by decide
      rw [←Nat.mod_mod_of_dvd b dv,hh]
      unfold original;decide +kernel
    exact residue101.2.2 (hh ▸ h (fits_mono fit (by omega)) small)
  intro ge n b fit
  exact more101 (fits_mono fit ge)

theorem plateau (i : ℕ) (lo : 97 ≤ i) (hi : i ≤ 108) :
    Forces Q (Nat.lcmUpto i) ↔
      (if i ≤ 102 then 12611 else if i ≤ 106 then 15451 else 17977) ≤ Q := by
  have same : ∀ x∈List.range 109, 97 ≤ x →
      Nat.lcmUpto x = if x ≤ 100 then M97 else if x ≤ 102 then M101 else if x ≤ 106 then M103 else M107 := by
    decide +kernel
  rw [same i (List.mem_range.mpr (by omega)) lo]
  split_ifs <;> first | omega | exact at_price97 | exact at_price101 | exact at_price103 | exact at_price107

end Window.Prefix
