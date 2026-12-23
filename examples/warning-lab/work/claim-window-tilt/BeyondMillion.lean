import EvenScreen
import OddScreen

namespace Window.Turn
open Window.K Window.Warning

-- This is a bound on the *binary length* of the row number.
def limit : ℕ := 2^25

theorem depth_paid : 8*limit+64=precision 28 ∧ limit=33554432 ∧
    precision 28=268435520 := by decide +kernel

theorem two_words : Clean (precision 28) := combine stream0 stream1

theorem complete (n : ℕ) (low : n<2^limit) : Extra n 16 ↔ n=33 :=
  excludes two_words depth_paid.1.le n low

theorem length_if {D u n : ℕ} (c : Clean D) (paid : 8*u+64≤D)
    (h : Later n) : u≤n.log2 := by
  have pos : 0<n := by have := (power_iff _ _).mp h.1;omega
  exact le_of_not_gt fun lt => h.2 ((excludes c paid _ ((Nat.log2_lt pos.ne').mp lt)).mp h.1)

theorem all_later {n : ℕ} (h : Later n) : limit≤n.log2 :=
  length_if two_words depth_paid.1.le h

theorem revised_window (s : Finset ℕ)
    (hits : ∀ n∈s, Extra n 16 ∧ InRange limit 4194301 n) : s.card≤2 :=
  parity_window (by decide : 8192≤limit) (by decide) s hits

theorem absolute_gaps {n m : ℕ} (h : Later n) (b : Later m) (lt : n<m) :
    (exponent 16 n%2=exponent 16 m%2 → exponent 16 n+67108820≤exponent 16 m) ∧
    (exponent 16 n%4=exponent 16 m%4 → exponent 16 n+134217668≤exponent 16 m) ∧
    (exponent 16 n%8=exponent 16 m%8 → exponent 16 n+268435392≤exponent 16 m) ∧
    (exponent 16 n%16=exponent 16 m%16 → exponent 16 n+536870864≤exponent 16 m) := by
  have l := all_later h
  rw [depth_paid.2.1] at l
  obtain ⟨q,t,u,v⟩ := all_four
  exact ⟨fun e => le_trans (by omega) (q _ _ lt h.1 h.2 b.1 e),
    fun e => le_trans (by omega) (t _ _ lt h.1 h.2 b.1 e),
    fun e => le_trans (by omega) (u _ _ lt h.1 h.2 b.1 e),
    fun e => le_trans (by omega) (v _ _ lt h.1 h.2 b.1 e)⟩

end Window.Turn
