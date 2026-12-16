import QuarterPrice

namespace Mixed
open ExactCut Seven MissingReply

def seven (m : ℕ) := [1,4*m,m,m,3*m+1,3*m+1,2*m]
def short (m x : ℕ) := seven m ++ [x]
def long (m x : ℕ) := ordinary m ++ short m x

variable {m x : ℕ}

theorem base_counts (hm : 5 ≤ m) :
    charge (last m) (seven m) = 1 ∧ charge (last m) (ordinary m) = 1 := by
  classical
  simp (disch := omega) [seven,ordinary,last,low,charge,ite_eq_right]

theorem if_works (hm : 5 ≤ m) (ok : solves m (m+1) (long m x) 0 1) : last m x := by
  classical
  have r := necessary hm (by decide : gap 0 1 ≤ 3) ok (by rfl)
  have h := (unpack (by omega : 3 ≤ m) (long m x)).2.1.trans r.back
  obtain ⟨a,b⟩ := base_counts hm
  rw [long,short,add_count,add_count,a,b,charge,charge] at h
  by_contra bad
  simp [bad,gap] at h

theorem complete_short (hm : 5 ≤ m) (ok : last m x) : solves m (m+1) (short m x) 1 0 := by
  apply ((decomposition hm (by decide : gap 1 0 ≤ 3)).mpr ?_).1
  rcases ok with rfl | rfl | low
  · left
    refine ⟨1,0,1,rfl,List.perm_iff_count.mpr ?_⟩
    intro v
    simp only [short,seven,clean,times,ordinary,reflected,List.count_append,List.count_cons,
      List.count_nil]
    omega
  · left
    refine ⟨0,1,1,rfl,List.perm_iff_count.mpr ?_⟩
    intro v
    simp only [short,seven,clean,times,inward,reflected,List.count_append,List.count_cons,
      List.count_nil]
    omega
  have lt : x < 2*m := by unfold Mixed.low at low;omega
  right
  refine ⟨0,0,0,x,Or.inl low,rfl,?_⟩
  simp [eight,clean,short,seven,times,lt]

theorem last_question (hm : 5 ≤ m) :
    (solves m (m+1) (short m x) 1 0 ↔ x = 4*m ∨ x = 2*m+1 ∨ low m x) ∧
    (solves m (m+1) (long m x) 0 1 ↔ x = 4*m ∨ x = 2*m+1 ∨ low m x) := by
  have ext (ok : solves m (m+1) (short m x) 1 0) : solves m (m+1) (long m x) 0 1 := by
    have p : solves m (m+1) (ordinary m) 0 0 :=
      sufficient (by omega) (ordinary_shape (by omega : 3 ≤ m)).rule
    exact distance_iff.mpr (join (g:=1) (h:=2) (distance_iff.mp p) (distance_iff.mp ok))
  exact ⟨⟨fun h => if_works hm (ext h),complete_short hm⟩,
    ⟨if_works hm,fun h => ext (complete_short hm h)⟩⟩
end Mixed
