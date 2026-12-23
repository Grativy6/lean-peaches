import FirstBands

namespace Window.PrimeBand
open Window.Growing

def repairs (s B : ℕ) : List (ℕ × ℕ) :=
  (List.range (B+1)).flatMap fun p =>
    ((List.range s).filter fun i => decide (0 < i ∧ p%2=1 ∧ s+2≤p ∧ 2*s≤p+1) &&
      resumed p s i && runsThrough p).map fun i => (p,i)

variable {p k s i B : ℕ}

theorem repairs_iff (prime : Nat.Prime p) (odd : Odd p) (fit : k+s+1=p)
    (positive : 0<k) (near : p≤2*k+3) (full : Full p)
    (small : fitAll s B=true) (pos : 0 < i) (lo : i < s) :
    (p,i)∈repairs s B ↔ ∃ j < s, p∣(entry s i j).natAbs := by
  constructor
  · intro h
    obtain ⟨r,_,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨u,yes,e⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have q := List.mem_filter.mp yes
    simp only [Bool.and_eq_true] at q
    exact (resumed_iff _ _ _).mp q.2.1.2
  · rintro ⟨j,l,d⟩
    have cap := (Nat.le_of_dvd (Nat.pos_of_ne_zero (never_zero pos l)) d).trans
      (fit_bound small pos lo l)
    refine List.mem_flatMap.mpr ⟨p,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr lo,?_⟩,rfl⟩⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    have o := Nat.odd_iff.mp odd
    exact ⟨⟨by omega,(resumed_iff _ _ _).mpr ⟨j,l,d⟩⟩,(through_iff _).mpr full⟩

theorem catalog (prime : Nat.Prime p) (odd : Odd p) (fit : k+s+1=p)
    (positive : 0<k) (near : p≤2*k+3) (small : fitAll s B=true) (b : ℕ) :
    Attainable k p b ↔ ¬Full p ∨ b%(p-1)≤k ∨ (p,p-1-b%(p-1))∈repairs s B := by
  rw [all_except prime odd fit near]
  by_cases h : Full p
  · by_cases el : b%(p-1)≤k
    · simp [el]
    · have t := Nat.mod_lt b (by have := prime.two_le;omega : 0<p-1)
      rw [repairs_iff prime odd fit positive near h small (by omega) (by omega)]
  · simp [h]

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem repairs1 : repairs 1 0=[] := by decide +kernel
theorem repairs2 : repairs 2 2=[] := by decide +kernel
theorem repairs3 : repairs 3 5=[(5,1),(5,2)] := by decide +kernel
theorem repairs4 : repairs 4 17=[(11,1),(13,3)] := by decide +kernel
theorem repairs5 : repairs 5 61=[(13,4),(19,2),(19,3),(61,4)] := by decide +kernel
theorem repairs6 : repairs 6 221=[(11,2),(11,4),(13,2),(13,5),(19,1),(19,2),
      (37,4),(59,1),(61,2)] := by decide +kernel

theorem five_steps (prime : Nat.Prime (k+5)) (large : 2≤k) (b : ℕ) :
    Attainable k (k+5) b ↔ ¬Full (k+5) ∨ b%(k+4)≤k ∨
      (k=6 ∨ k=8) ∧ b%(k+4)=9 := by
  have h := catalog prime (prime.odd_of_ne_two (by omega)) (by omega : k+4+1=k+5)
    (by omega) (by omega) small_values.2.2.2.1 b
  rw [h,repairs4]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  have t := Nat.mod_lt b (by omega : 0<k+4)
  rw [show k+5-1=k+4 by omega]
  exact or_congr Iff.rfl (by omega)

theorem new_29 (b : ℕ) : Attainable 24 29 b ↔ b%28≤24 := by
  have e := five_steps (k:=24) (by norm_num) (by decide) b
  have u : Full (24+5) := (through_iff _).mp (by decide +kernel)
  rw [e,or_iff_right (not_not.mpr u)]
  norm_num

end Window.PrimeBand
