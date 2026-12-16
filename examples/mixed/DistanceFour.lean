import Relay
import MixedPrices

namespace Mixed
open ExactCut Seven MissingReply

def distance (m g : ℕ) (xs : List ℕ) :=
  ∀ (i j : Model) (r t : Finset ℕ), exactLoss (row m i) r (m+1) →
    exactLoss (row m j) t (m+1) → i ≠ j → g ≤ charge (diff r t) xs

variable {m e f g : ℕ} {xs : List ℕ}

theorem distance_iff : solves m (m+1) xs e f ↔ distance m (gap e f) xs := by
  unfold solves
  rw [target_iff]
  constructor
  · intro ok i j r t hr ht ne
    rw [actual]
    exact ok ⟨(i,r),hr⟩ ⟨(j,t),ht⟩ ne
  rintro ok ⟨⟨i,r⟩,hr⟩ ⟨⟨j,t⟩,ht⟩ ne
  exact (actual r t xs) ▸ ok i j r t hr ht ne

theorem guard_ac (hm : 5 ≤ m) {r t : Finset ℕ}
    (hr : exactLoss (row m 0) r (m+1)) (ht : exactLoss (row m 2) t (m+1))
    (same : m ∈ r ↔ m ∈ t) (also : 3*m+1 ∈ r ↔ 3*m+1 ∈ t) :
    4 ≤ charge (diff r t) (rails m) := by
  classical
  rcases outer_cases (by omega) hr ht same also with h|h|h|h|h
  · apply le_trans _ (mono h _)
    simp (disch := omega) [rails,endsOnly,charge,ite_eq_right]
  · apply le_trans _ (mono h _)
    simp (disch := omega) [rails,centerWith,charge,ite_eq_right]
  · apply le_trans _ (mono h _)
    simp (disch := omega) [rails,centerWith,charge,ite_eq_right]
  · apply le_trans _ (mono h _)
    simp (disch := omega) [rails,last,low,charge,ite_eq_right]
    exact le_of_eq (ite_eq_left (by omega)).symm
  apply le_trans _ (mono h _)
  simp (disch := omega) [rails,first,high,charge,ite_eq_right]
  exact le_of_eq (ite_eq_left (by omega)).symm

theorem distance_four (hm : 5 ≤ m) : distance m 4 (relay m) := by
  classical
  intro i j r t hr ht ne
  by_cases same : m ∈ r ↔ m ∈ t
  · by_cases also : 3*m+1 ∈ r ↔ 3*m+1 ∈ t
    · have B : i=1 ↔ j=1 := by
        have size : 2 ≤ m := by omega
        rw [←noB size (by omega) hr,←noB size (by omega) ht,same,also]
      have other : (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) :=
        (by decide : ∀ i j : Model, (i=1 ↔ j=1) → i ≠ j →
          (i=0 ∧ j=2) ∨ (i=2 ∧ j=0)) i j B ne
      have h : 4 ≤ charge (diff r t) (rails m) := by
        rcases other with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact guard_ac hm hr ht same also
        rw [flip]
        exact guard_ac hm ht hr same.symm also.symm
      rw [relay,add_count,rest,add_count]
      omega
    apply le_trans _ (individual (x:=3*m+1) also)
    rw [relay,List.count_append,rest,List.count_append]
    have h : [3*m,3*m+1,3*m+1,3*m+1,3*m+1].count (3*m+1) = 4 := by simp
    omega
  obtain ⟨x,hx,h⟩ := one_more hm hr ht ne
  have plus := (List.count_pos_iff.mpr hx).trans_le (individual (r:=r) (t:=t) h)
  have three : charge (diff r t) [m,m,m] = 3 := by
    have a : diff r t m := same
    simp [charge,a]
  rw [relay,add_count,three]
  omega
end Mixed
