import BlockGate
import BlockAt12207
import BlockAt12335
import BlockAt34863
import BlockAt178095
import BlockAt223279

noncomputable section
namespace Stripes.Longest
open Slide Finset Filter Topology Window.Roots

def allowed (r : ℕ) :=
  r=2095 ∨ r=6063 ∨ r=10287 ∨ r=12207 ∨ r=12335 ∨ r=14255

theorem known {r : ℕ} : 0 < firstAt r ↔ allowed r := by
  unfold firstAt allowed
  split_ifs <;> omega

theorem first_six {r : ℕ} (hit : allowed r) :
    firstAt r%16384=r ∧ fullBlock (firstAt r) ∧
    ∀ s, s%16384=r → fullBlock s → firstAt r ≤ s := by
  refine ⟨?_,?_,fun s eq ok => eq ▸ (lower ok).2⟩
  · rcases hit with e|e|e|e|e|e <;> rw [e] <;> decide
  rcases hit with e|e|e|e|e|e <;> rw [e]
  · exact block34863
  · exact first_block
  · exact block223279
  · exact block12207
  · exact block12335
  exact block178095

theorem possible (r : ℕ) :
    (∃ s, s%16384=r ∧ fullBlock s) ↔ allowed r := by
  constructor
  · rintro ⟨s,rfl,ok⟩
    exact known.mp (lower ok).1
  intro h
  exact ⟨firstAt r,(first_six h).1,(first_six h).2.1⟩

theorem recurring (r : ℕ) :
    (∀ N, ∃ s > N, s%16384=r ∧ fullBlock s) ↔ allowed r := by
  constructor
  · intro h
    obtain ⟨s,_,rem,ok⟩ := h 0
    exact (possible r).mp ⟨s,rem,ok⟩
  intro hit N
  obtain ⟨eq,full,_⟩ := first_six hit
  obtain ⟨x,large,step,ok⟩ :=
    arithmetic (Ico (firstAt r) (firstAt r+44)) 16384 (by decide) N
  refine ⟨firstAt r+x,by omega,?_,?_⟩
  · rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd step,add_zero,Nat.mod_mod,eq]
  intro j hi
  rw [add_right_comm]
  exact keeps_full ok (mem_Ico.mpr (by omega)) (full j hi)

def region : Finset ℕ :=
  ({2095,6063,10287,12207,12335,14255} : Finset ℕ).biUnion
     (fun r => Ico (firstAt r) (firstAt r+44))

def simultaneousBlocks (x : ℕ) :=
  ∀ r, allowed r → fullBlock (firstAt r+x)

theorem simultaneous (x : ℕ) : Repeats region x ↔ simultaneousBlocks x := by
  constructor
  · intro copies r hit j lo
    have mem : firstAt r+j ∈ region := by
      apply mem_biUnion.mpr
      exact ⟨r,by simpa [allowed] using hit,mem_Ico.mpr (by omega)⟩
    rw [add_right_comm]
    exact keeps_full copies mem ((first_six hit).2.1 j lo)
  intro all b inside
  obtain ⟨r,hit,mem⟩ := mem_biUnion.mp inside
  have ok : allowed r := by simpa [allowed] using hit
  obtain ⟨lo,hi⟩ := mem_Ico.mp mem
  have base := (first_six ok).2.1 (b-firstAt r) (by omega)
  have next := all r ok (b-firstAt r) (by omega)
  rw [Nat.add_sub_of_le lo] at base
  rw [add_right_comm,Nat.add_sub_of_le lo] at next
  rw [deficit,deficit,base,next,Nat.sub_self,Nat.sub_self]

open scoped Classical in
theorem six_density :
    Tendsto (fun N : ℕ => (((range N).filter fun e => simultaneousBlocks (2^e)).card:ℝ)/N)
      atTop (𝓝 1) := by
  simpa only [copies,simultaneous] using density_one region

/-- Every admitted ending also allows all 44 positions to lose at
    least a prescribed number of pairs, arbitrarily far out. -/
theorem same_ending (r : ℕ) (hit : allowed r) (N h : ℕ) :
    (∃ s>N, s%16384=r ∧ fullBlock s) ∧
    ∃ b d : ℕ, N < b ∧ 0 < d ∧ 16384 ∣ d ∧ ∀ n,
      (b+d*n)%16384=r ∧ ∀ j<44, (places (b+d*n+j)).card+2*h ≤ b+d*n+j := by
  obtain ⟨b,d,large,pos,step,yes⟩ :=
    Intervals.losing_blocks 44 h r 16384 N (by decide) (zero_lt_one : (0:ℝ)<1)
  have room : r<16384 := by unfold allowed at hit;omega
  refine ⟨(recurring r).mpr hit N,b,d,large,pos,step,?_⟩
  intro n
  have rem := (yes n).1
  rw [Nat.ModEq,Nat.mod_eq_of_lt room] at rem
  exact ⟨rem,fun j hi => ((yes n).2 j hi).1⟩

end Stripes.Longest
