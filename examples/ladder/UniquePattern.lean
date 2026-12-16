import ForcedStrip

namespace Ladder
open Mixed ExactCut MissingReply

variable {m n g k : ℕ} {xs : List ℕ}

theorem unique_pattern (hm : 4 ≤ m) (even : m=2*n+2) (scale : g=(2*m-5)*k)
    (c : Checks m g xs) (few : endCount m xs + k ≤ g) :
    xs.Perm (times (pattern m n) k) := by
  have p := packing hm even scale c few
  have size : xs.length = (times (pattern m n) k).length := by
    rw [c.length,scale,length_times,size_pattern hm even,Nat.mul_assoc]
  obtain ⟨a,b,u,v,l,h⟩ := heavy_counts hm even
  have sub : (times (pattern m n) k).Subperm xs := by
    rw [List.subperm_ext_iff]
    intro x hx
    have t := in_times _ hx
    rw [count_times]
    by_cases coreX : core m x
    · rcases coreX with e|e|e|e|e|e <;> subst x
      · rw [u,p.u]
      · rw [v,p.v]
      · rw [a,p.a]
      · rw [b,p.b]
      · rw [l,p.c]
      rw [h,p.d]
    have off : x ∉ heavy m n := fun z => coreX (heavy_slots hm z)
    have inside := (List.mem_append.mp t).resolve_left off
    rw [pattern,List.count_append,List.count_eq_zero.mpr off,side_count even inside,zero_add,one_mul]
    rcases List.mem_append.mp inside with y|y
    · obtain ⟨i,lt,rfl⟩ := (in_strip ..).mp y
      exact (force_low hm even scale c few p i lt).1.ge
    obtain ⟨i,lt,rfl⟩ := (in_strip ..).mp y
    exact (force_high hm even scale c few p i lt).1.ge
  exact (sub.perm_of_length_le size.le).symm

theorem rigidity {e f : ℕ} (hm : 4 ≤ m) (even : m=2*n+2)
    (scale : gap e f=(2*m-5)*k) :
    (solves m (m+1) xs e f ∧ xs.length=4*gap e f ∧ endCount m xs + k ≤ gap e f) ↔
    xs.Perm (times (pattern m n) k) := by
  constructor
  · rintro ⟨ok,len,few⟩
    exact unique_pattern hm even scale (necessary hm ok len) few
  intro perm
  obtain ⟨ok,cost⟩ := pattern_ok hm even
  refine ⟨distance_iff.mpr ?_,?_,?_⟩
  · rw [scale]
    intro i j r t hr ht ne
    rw [perm_count perm]
    exact repeat_distance ok k _ _ _ _ hr ht ne
  · rw [perm.length_eq,length_times,size_pattern hm even,scale,Nat.mul_assoc]
  unfold endCount at *
  rw [perm.count_eq,perm.count_eq,count_times,count_times,←Nat.add_mul,cost,scale,
      show 2*m-5=2*m-6+1 by omega,Nat.add_mul,one_mul]

theorem only_108 (xs : List ℕ) :
    (solves 16 17 xs 0 13 ∧ xs.length = 108 ∧ endCount 16 xs ≤ 26) ↔
      xs.Perm (pattern 16 7) := by
  have z := rigidity (xs:=xs) (m:=16) (n:=7) (k:=1) (e:=0) (f:=13)
    (by decide) (by decide) (by decide)
  rw [← Nat.lt_succ_iff]
  simpa [times,gap] using z
end Ladder
