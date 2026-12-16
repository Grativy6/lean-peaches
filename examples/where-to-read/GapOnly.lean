import Cheap

/-! Even when the sender only sees the gap and the receiver only sees
the number returned, eight addresses suffice for first columns 1 through 19. -/
namespace PrimeWorkshop.Column
open Handle

/-- The selector sees only s = gap + 1. Its output must be among the
declared positions. The decoder never sees that output. -/
def byGap (N b : ℕ) :=
  ∃ (select decode : ℕ → ℕ) (L : Finset ℕ), L.card ≤ b ∧
    ∀ x : Case, ask x ≤ N → clear x →
      select (ask x) ∈ L ∧ works decode x (select (ask x))

theorem forget {N b : ℕ} (h : byGap N b) : blind N b := by
  obtain ⟨s,f,L,small,ok⟩ := h
  exact ⟨f,L,small,fun x cap pre => ⟨_,ok x cap pre⟩⟩

/-- Merge the two blocks ending at 4 and 6. In the exceptional
cases the target is 5 and its preceding reading guarantees a miss. -/
def send (s : ℕ) := if last s = 4 then 6 else last s

theorem four_block (s : ℕ) (h : last s = 4) : s = 3 ∨ s = 4 := by
  have le := (after s).1
  rw [last] at h
  by_contra! fail
  have q := soon (by omega : s < 3) Nat.prime_three
  omega

theorem lose_five (x : Case) (p : x.p = 5) (pre : clear x)
    (at4 : ask x = 3 ∨ ask x = 4) : reading x.n x.g 6 = 1 := by
  have le := x.ok.2.1
  unfold ask gap at at4
  have div : x.n.choose 6 ∣ x.n.choose (x.n-x.p) := by
    rw [p]
    rcases (show x.n = 7 ∨ x.n = 8 by omega) with e|e <;> rw [e] <;> decide +kernel
  apply Nat.eq_one_of_dvd_one
  change reading x.n x.g (x.n-x.p) = 1 at pre
  rw [←pre]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans div)

theorem gap_read (x : Case) (pre : clear x) :
    works (exceptOne 5) x (send (ask x)) := by
  unfold send
  split
  · rename_i h
    have block := four_block _ h
    have ne6 : x.p ≠ 6 := fun e => (by norm_num : ¬Nat.Prime 6) (e ▸ x.ok.1)
    have lower := (band.mp (pick x)).2
    rw [h] at lower
    by_cases e : x.p = 5
    · have le := x.ok.2.1
      have row : 6 < x.n := by unfold ask gap at block;omega
      exact ⟨by decide,row,by simp [lose_five x e pre block,exceptOne,e]⟩
    exact ordinary pre (band.mpr ⟨by omega,by omega⟩)
  exact ordinary pre (pick x)

theorem by_gap_price {N b : ℕ} (lo : 5 ≤ N) :
    byGap N b ↔ Nat.primeCounting N ≤ b := by
  constructor
  · exact fun h => (blind_price (by omega : 3 ≤ N)).mp (forget h)
  intro le
  have four := listed (by omega : 3 ≤ N) Nat.prime_three fifth (i:=4)
  have six := listed lo (by norm_num) seventh (i:=6)
  refine ⟨send,exceptOne 5,_,(one_less four).trans le,?_⟩
  intro x cap pre
  refine ⟨?_,gap_read x pre⟩
  rw [send]
  split
  · exact Finset.mem_erase.mpr ⟨by decide,six⟩
  · rename_i h
    exact Finset.mem_erase.mpr ⟨h,pick_mem x cap⟩

#print axioms by_gap_price
end PrimeWorkshop.Column
