import Reserves
import SmallRow

namespace Ladder
open ExactCut Mixed Seven MissingReply Finset
variable {m g : ℕ} {xs : List ℕ}

theorem extra_position (hm : 4 ≤ m) {i j : Model} {r t : Finset ℕ}
    (hr : exactLoss (row m i) r (m+1)) (ht : exactLoss (row m j) t (m+1))
    (ne : i ≠ j) : ∃ x ∈ rest m, diff r t x := by
  by_cases large : 5 ≤ m
  · exact one_more large hr ht ne
  have eq : m = 4 := by omega
  subst m
  obtain ⟨s,hs,rfl⟩ := (lists (by decide) i r).mp hr
  obtain ⟨u,hu,rfl⟩ := (lists (by decide) j t).mp ht
  have grid : ∀ i j : Model, i ≠ j → ∀ s t : Fin 12,
      (rest 4).any (fun x => bit i s x != bit j t x) = true := by decide +kernel
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp (grid i j ne ⟨s,by omega⟩ ⟨u,by omega⟩)
  refine ⟨x,hx,?_⟩
  change (bit i s x != bit j u x) = true at h
  rw [← bit_correct,← bit_correct] at h
  simpa [answer,diff] using h

theorem corner (hm : 4 ≤ m) (chk : Checks m g xs) {i j : Model} {r t : Finset ℕ}
    (hr : exactLoss (row m i) r (m+1)) (ht : exactLoss (row m j) t (m+1))
    (ne : i ≠ j) (sep : diff r t m ∨ diff r t (3*m+1)) :
    g ≤ charge (diff r t) xs := by
  rcases sep with first|second
  · obtain ⟨x,hx,dx⟩ := extra_position hm hr ht ne
    obtain ⟨d,c,_⟩ := spare hm chk hx
    exact c.trans (both d.symm first dx xs)
  have size : 2 ≤ m := by omega
  obtain ⟨s,hs,rfl⟩ := (lists size _ _).mp hr
  obtain ⟨u,hu,rfl⟩ := (lists size _ _).mp ht
  let d := m+1
  let R := atCut m i (4*m-d-s) d
  let T := atCut m j (4*m-d-u) d
  have rr : exactLoss (row m i) R d := (lists size i R).mpr ⟨_,by unfold d;omega,rfl⟩
  have tt : exactLoss (row m j) T d := (lists size j T).mpr ⟨_,by unfold d;omega,rfl⟩
  obtain ⟨x,hx,dx⟩ := extra_position hm rr tt ne
  have lim : x ≤ 4*m+1 := by simp [rest,rails] at hx;omega
  obtain ⟨_,_,e,c⟩ := spare hm chk hx
  refine c.trans (both e.symm second ?_ xs)
  have f : flipAt m (flipAt m x) = x := by unfold flipAt;omega
  unfold diff
  rw [mirror size hs (by unfold flipAt; omega),mirror size hu (by unfold flipAt; omega),f]
  exact dx
end Ladder
