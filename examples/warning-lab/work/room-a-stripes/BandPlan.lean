import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card

/- A plan lists an inclusive last width and a digit position. The next
   position will supply the opposite digit. Positions start at zero. -/
namespace Stripes.Binary
open Finset

def bandLo (m : ℕ) := min (m-58) ((2*m+7*m.log2+17)/3)
def bandHi (m : ℕ) := m-m.log2
def mixed (x m : ℕ) (D : Finset ℕ) : Prop :=
  ∀ c : Bool, ∃ j ∈ D, bandLo m ≤ j ∧ j < bandHi m ∧ x.testBit j=c

def slots : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (_,j) :: rest => insert j (insert (j+1) (slots rest))

def plan (x depth last m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (last < m)
  | (n,j) :: rest =>
    decide (m ≤ n ∧ bandLo n ≤ j ∧ j+2 ≤ bandHi m ∧ j+3 ≤ depth ∧
      x.testBit j ≠ x.testBit (j+1)) && plan x depth last (n+1) rest

variable {x depth last a m n j : ℕ} {S : List (ℕ × ℕ)} {D : Finset ℕ}

theorem left_grows (le : m ≤ n) : bandLo m ≤ bandLo n := by
  have order : m.log2 ≤ n.log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right le
  unfold bandLo
  omega

theorem right_grows (le : m ≤ n) : bandHi m ≤ bandHi n := by
  induction n,le using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have cap : (k+1).log2 < k.log2+2 := by
      rw [Nat.log2_lt (by omega),show k.log2+2=k.log2+1+1 by omega,Nat.pow_succ]
      have := Nat.lt_log2_self (n:=k)
      omega
    unfold bandHi at *
    omega

theorem slot_count (S : List (ℕ × ℕ)) : (slots S).card ≤ 2*S.length := by
  induction S with
  | nil => simp [slots]
  | cons pair S ih =>
    obtain ⟨n,j⟩ := pair
    rw [slots,List.length_cons]
    have := card_insert_le j (insert (j+1) (slots S))
    have := card_insert_le (j+1) (slots S)
    omega

theorem plan_sound (run : plan x depth last a S = true) (lo : a ≤ m) (hi : m ≤ last) :
    mixed x m (slots S) := by
  induction S generalizing a with
  | nil => simp [plan] at run;omega
  | cons pair S ih =>
    obtain ⟨n,j⟩ := pair
    simp only [plan,Bool.and_eq_true,decide_eq_true_eq] at run
    obtain ⟨⟨_,small,large,_,diff⟩,tail⟩ := run
    intro c
    rw [slots]
    by_cases edge : m ≤ n
    · have pos := (left_grows edge).trans small
      have top := large.trans (right_grows lo)
      by_cases same : x.testBit j=c
      · exact ⟨j,by simp,pos,by omega,same⟩
      have other : x.testBit (j+1)=c := by
        cases c <;> cases a1 : x.testBit j <;> cases a2 : x.testBit (j+1) <;> simp_all
      exact ⟨j+1,by simp,by omega,by omega,other⟩
    obtain ⟨k,mem,valid⟩ := ih tail (by omega) c
    exact ⟨k,mem_insert_of_mem (mem_insert_of_mem mem),valid⟩

theorem plan_depth (run : plan x depth last a S = true) (mem : j ∈ slots S) :
    j+2 ≤ depth := by
  induction S generalizing a with
  | nil => simp [slots] at mem
  | cons pair S ih =>
    obtain ⟨n,k⟩ := pair
    simp only [plan,Bool.and_eq_true,decide_eq_true_eq] at run
    obtain ⟨⟨_,_,_,enough,_⟩,tail⟩ := run
    simp only [slots,mem_insert] at mem
    rcases mem with h|h|h
    · omega
    · omega
    exact ih tail h

end Stripes.Binary
