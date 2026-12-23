import MaskCount

namespace Stripes.Left
open Expansion

variable {m r s t u v q : ℕ}

/-- The comparison for s=4 ends at position 13. If p≥5, the
    last comparison ends at 2p+6, counting positions from one. -/
def headLength (m : ℕ) := if m.log2=4 then 13 else 2*m.log2+6

def seen (m t : ℕ) := (prefixValue m (headLength m) t,t%2)

theorem head_room (late : 28 ≤ m) :
    13 ≤ headLength m ∧ m.log2+9 ≤ headLength m ∧ headLength m+1 ≤ m := by
  obtain ⟨a,b⟩ := covers late
  unfold headLength
  split <;> omega

theorem shorter_prefix (room : r ≤ m) (le : s ≤ r) (t : ℕ) :
    prefixValue m s t=prefixValue m r t/2^(r-s) := by
  rw [prefixValue,prefixValue,Nat.div_div_eq_div_mul,← pow_add,
    show m-r+(r-s)=m-s by omega]

theorem read_zeros (room : s+r ≤ m) (t : ℕ) :
    zeros m t s r ↔ prefixValue m (s+r) t % 2^r=0 := by
  rw [zeros,← Nat.div_eq_zero_iff_lt (Nat.two_pow_pos (m-s-r))]
  have div := Nat.mod_mul_right_div_self t (2^(m-s-r)) (2^r)
  rw [← pow_add,Nat.sub_add_cancel (show r ≤ m-s by omega)] at div
  rw [div,prefixValue,show m-(s+r)=m-s-r by omega]

theorem same_screen (late : 28 ≤ m) (eq : seen m t=seen m u) :
    openCase m t ↔ openCase m u := by
  obtain ⟨lo,_,room⟩ := head_room late
  have prefixEq : prefixValue m (headLength m) t=prefixValue m (headLength m) u :=
    congrArg Prod.fst eq
  have parity : t%2=u%2 := congrArg Prod.snd eq
  have past (r : ℕ) (le : r ≤ headLength m) :
      prefixValue m r t=prefixValue m r u := by
    rw [shorter_prefix (by omega : headLength m ≤ m) le t,
      shorter_prefix (by omega : headLength m ≤ m) le u,prefixEq]
  have first : front m t ↔ front m u := by
    simp only [front,strip,Nat.odd_iff,parity,past 10 (by omega)]
  have second : zeros m t 4 9 ↔ zeros m u 4 9 := by
    rw [read_zeros (by omega),read_zeros (by omega),past (4+9) (by omega)]
  have rest (s : ℕ) (low : 5 ≤ s) (hi : s ≤ m.log2) :
      zeros m t s (s+6) ↔ zeros m u s (s+6) := by
    have le : s+(s+6) ≤ headLength m := by
      rw [headLength,ite_eq_right (by omega : m.log2≠4)]
      omega
    rw [read_zeros (by omega),read_zeros (by omega),past _ le]
  rw [openCase,openCase,first,second]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨s,low,hi,h⟩
    exact ⟨s,low,hi,(rest s low hi).mp h⟩
  rintro ⟨s,low,hi,h⟩
  exact ⟨s,low,hi,(rest s low hi).mpr h⟩

theorem every_completion (late : 28 ≤ m) (closed : ¬openCase m t)
    (eq : seen m t=seen m u) (fit : u ≤ 2^(m-1)) : Full m u := by
  by_contra loss
  exact closed ((same_screen late eq).mpr (must_open late fit loss))

end Stripes.Left
