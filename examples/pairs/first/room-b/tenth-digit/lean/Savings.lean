import ShortSeed
import AnyPrecision
open Tenth Stripes.Seven Stripes.Slide Stripes.Center
open Window.Roots (places)
noncomputable section

namespace Savings

def neN (a b : Nat) := a ≠ b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def minusN (a b : Nat) := a-b
def timesN (a b : Nat) := a*b
abbrev Num := Nat
def allU (f : Num → Prop) := ∀ u, f u
def someU (f : Num → Prop) := ∃ u, f u
def pos (u : Num) := 0 < u
def oddU (u : Num) := Odd u
def offset (n : Nat) (u : Num) := 0 < u ∧ Odd u ∧ 15*u < 2^n
def modulus (h : Nat) (M : Num) := 2^h*M
def same (d : Nat) (j : Num) := j ≡ 54351 [MOD 2^d]
def inRange (j : Num) := j ≤ 46111
def rival : Num := 6735
def unpaid (n : Nat) (u : Num) (d : Nat) := ¬ (2^n:ℤ)^2*2^d ∣ charge (2^n) u
def stop := cutoff
def rejects (m : Nat) (u : Num) (j r : Nat) :=
  ¬High (shortMoment (input m u) (7+jump m u) j) (↑r)
def half (m t : Nat) := t ≤ 2^(m-1)
def lossAt (m t : Nat) := (places (row 1 m t)).card ≠ row 1 m t
def clue (m t i : Nat) := ∃ a z u d, Stripes.SquareTest.Trace m 2 1 t a i z u ∧
  4 ≤ d ∧ Stripes.Frequency.Seed (row 1 m t) a d
def onInputs (P : (Nat → Nat → Prop) → (Nat → Nat → Nat → Prop) → Prop) := P lossAt clue

def Candidate : Nat → Num → Prop :=
fun d j => both (pos j) (both (inRange j) (same d j))

def Fixed : Nat → Prop :=
fun d => someN (fun h => someU (fun M => both (pos M) (both (oddU M)
  (someN (fun floor => allN (fun n => allU (fun u => allU (fun j =>
    implies (leN floor n) (implies (offset n u) (implies (Candidate d j)
      (negP (agrees (modulus h M) n u j))))))))))))

def PlainLaw : Prop :=
allN (fun d => iffP (negP (someU (fun j => Candidate d j))) (leN 16 d))

def TenLaw : Prop :=
allN (fun n => allU (fun u => allU (fun j =>
  implies (Candidate 10 j) (negP (agrees budget n u j)))))

def NineLaw : Prop :=
allU (fun M => allN (fun h => allN (fun floor => implies (pos M) (implies (oddU M)
  (someN (fun n => someU (fun u =>
    both (leN floor n) (both (offset n u) (both (Candidate 9 rival)
      (agrees (modulus h M) n u rival))))))))))

def SharpLaw : Prop :=
allN (fun d => iffP (Fixed d) (leN 10 d))

def ChargeLaw : Prop :=
allN (fun n => allU (fun u => implies (leN 16 n) (implies (offset n u)
  (unpaid n u 10))))

def CutLaw : Prop :=
allN (fun m => implies (leN 28 m) (ltN (stop m) (plusN (timesN 5 m) 7)))

def ShortLaw : Prop :=
allN (fun m => allU (fun u => allN (fun j =>
  implies (leN 28 m) (implies (offset (minusN m 2) u)
    (implies (leN (stop m) j) (implies (leN j (plusN (timesN 5 m) 7))
      (rejects m u j (plusN (timesN 3 m) 6))))))))

def OriginalLaw : Prop :=
onInputs (fun loss witness => allN (fun m => allN (fun t =>
  implies (leN 28 m) (implies (half m t) (implies (loss m t)
    (someN (fun i => both (neN i 7) (both (leN 4 i) (witness m t i)))))))))

def ExclusionLaw : Prop :=
onInputs (fun _ witness => allN (fun m => allN (fun t => allN (fun i =>
  implies (leN 28 m) (implies (half m t) (implies (leN 4 i)
    (implies (witness m t i) (neN i 7))))))))

theorem plain_law : PlainLaw := by
  intro d
  constructor
  · intro no
    change 16 ≤ d
    by_contra lt
    have w : (21583:ℕ) ≡ 54351 [MOD 2^15] := by decide
    exact no ⟨21583,by unfold pos;decide,by unfold inRange;decide,Nat.ModEq.of_dvd
      (pow_dvd_pow 2 (by omega : d ≤ 15)) w⟩
  · rintro ge ⟨j,_,bound,res⟩
    have h := Nat.ModEq.of_dvd (pow_dvd_pow 2 (show 16 ≤ d from ge)) res
    change j%65536=54351 at h
    change j ≤ (46111:Nat) at bound
    have less : (j:Nat) < 65536 := lt_of_le_of_lt bound (by decide)
    rw [Nat.mod_eq_of_lt less] at h
    rw [h] at bound
    exact (by decide : ¬(54351:Nat) ≤ 46111) bound

theorem ten_law : TenLaw := by
  rintro n u j ⟨_,bound,last⟩
  exact Tenth.ten bound last

theorem nine_law : NineLaw := by
  intro M h floor _ odd
  obtain ⟨n,u,late,positive,parity,small,pay⟩ := Tenth.nine odd h floor
  exact ⟨n,u,late,⟨positive,parity,small⟩,⟨by unfold pos;decide,by unfold inRange;decide,by unfold same;decide⟩,pay⟩

theorem sharp_law : SharpLaw := by
  intro d
  constructor
  · rintro ⟨h,M,live,odd,floor,escape⟩
    change 10 ≤ d
    by_contra bad
    obtain ⟨n,u,late,ok,⟨lo,hi,same9⟩,pay⟩ := nine_law M h floor live odd
    exact escape n u rival late ok ⟨lo,hi,Nat.ModEq.of_dvd
      (pow_dvd_pow 2 (by omega : d ≤ 9)) same9⟩ pay
  · intro ge
    refine ⟨0,budget,by unfold pos;decide,by unfold oddU;decide,0,?_⟩
    rintro n u j _ _ ⟨lo,hi,matchD⟩
    have tenBits := Nat.ModEq.of_dvd (pow_dvd_pow 2 (show 10 ≤ d from ge)) matchD
    exact ten_law n u j ⟨lo,hi,tenBits⟩

theorem charge_law : ChargeLaw := by
  rintro n u start ⟨positive,_,short⟩
  exact Tenth.no_charge start positive short

theorem cut_law : CutLaw := by
  intro m late
  exact Tenth.short_bound late

theorem short_law : ShortLaw := by
  rintro m u j late ⟨_,parity,short⟩ low hi
  exact Tenth.shorter late parity short low hi

theorem original_law : OriginalLaw := by
  intro m t late fit loss
  obtain ⟨a,i,z,u,d,diff,tr,low,old,seed⟩ := Stripes.Seven.off_seven late fit loss
  exact ⟨i,diff,low,a,z,u,d,tr,old,seed⟩

theorem exclusion_law : ExclusionLaw := by
  rintro m t i late fit index ⟨a,z,u,d,tr,old,seed⟩
  exact Tenth.excludeSeven late fit tr index old seed

end Savings
