import Fork
import Window

/- Three labels. The gap between two copies of 1 determines
   whether an extra 1 gives the writer a chance to change tracks. -/
namespace Trio
open Stride Preview Fork

def tag (k i : Nat) : Mark :=
  if k<i then 2 else if i=1 ∨ i=k then 1 else 0

def row (k n : Nat) := List.ofFn fun i : Fin n => tag k i.val

theorem read {k n i b} (h : (row k n)[i]? = some b) :
    tag k i = b := by
  obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp h
  simpa [row] using e

theorem write {k n i b} (h : i<n) (e : tag k i = b) :
    (row k n)[i]? = some b := by simp [row,h,e]

theorem zero {k i} (e : tag k i=0) : i < k ∧ i ≠ 1 := by
  unfold tag at e
  split at e
  · contradiction
  · split at e
    · contradiction
    · omega

theorem one {k i} (e : tag k i=1) : i=1 ∨ i=k := by
  unfold tag at e
  split at e
  · contradiction
  · split at e
    · assumption
    · contradiction

theorem two {k i} (e : tag k i=2) : k<i := by
  unfold tag at e
  split at e
  · assumption
  · split at e <;> contradiction

def rest (r : Nat) (b : Mark) := (1 : Mark) :: (List.replicate r 1 ++ [b])

theorem left {J k n} (step : 2 ≤ J) (gap : J<k) (room : k+1<n) (r : Nat) :
    start (row k n) false J 0 (rest r 0) 0 := by
  refine ⟨stay (write (by omega) ?_),1,?_,wait_here r (write (by omega) ?_) ?_⟩
  · simp [tag,show 0 ≠ k by omega]
  · exact ⟨by omega,by omega,write (by omega) (by simp [tag,show ¬ k < 1 by omega]),by simp⟩
  · simp [tag,show ¬ k < 1 by omega]
  exact ⟨2,⟨by omega,by omega,write (by omega) (by simp [tag,show ¬ k < 2 by omega,
    show 2 ≠ k by omega]),by simp⟩,True.intro⟩

theorem right {J k n} (step : 2 ≤ J) (gap : J<k) (jump : k ≤ 2*J)
    (room : k+1<n) (r : Nat) : start (row k n) false J 0 (rest r 2) J := by
  refine ⟨?_,k,?_,wait_here r (write (by omega) (by simp [tag])) ?_⟩
  · exact ⟨by omega,by omega,write (by omega) (by simp [tag,show ¬ k<J by omega,
      show J ≠ 1 by omega,show J ≠ k by omega]),by simp⟩
  · exact ⟨by omega,by omega,write (by omega) (by simp [tag]),by simp⟩
  exact ⟨k+1,⟨by omega,by omega,write (by omega) (by simp [tag]),by simp⟩,True.intro⟩

theorem first_low {J k n i r} (h : start (row k n) false J 0 (rest r 0) i) : i=0 := by
  obtain ⟨m,j,v,p⟩ := h
  have l := v.1
  have z := zero (read m.2.2.1)
  have y := one (read v.2.2.1)
  apply Classical.byContradiction
  intro diff
  refine throughout (P:=fun b => k ≤ b) r ?_ ?_ j (by omega) p
  · exact fun _ _ u q => Nat.le_trans u q.1
  · rintro t w ⟨u,x,_⟩
    have bound := zero (read x.2.2.1)
    have le := x.1
    omega

theorem last_low {J k n} (gap : J<k) :
    ¬ reachable (row k n) false J 1 [2] := by
  rintro ⟨t,x,_⟩
  have bound := two (read x.2.2.1)
  have le := x.2.1
  omega

theorem clash {J k n r d} (step : 2 ≤ J) (gap : J<k) (jump : k ≤ 2*J)
    (room : k+1<n) (lock : r=0 ∨ J+1<k) (peek : d ≤ r+1) :
    ¬ knows (row k n) false J d := by
  refine obstruction (a:=(0 : Mark)) (xs:=rest r 0) (ys:=rest r 2)
    ⟨0,left step gap room r⟩ ⟨J,right step gap jump room r⟩ ?_ ?_ ?_
  · unfold rest
    rw [← List.cons_append,← List.cons_append,← List.replicate_succ]
    exact same_view peek _ _
  · simp [rest]
  intro i p q
  have e := first_low p
  subst i
  obtain ⟨_,j,v,h⟩ := q
  have l := v.2.1
  have b := one (read v.2.2.1)
  have eq : j=1 := by omega
  subst j
  rcases lock with u|u
  · subst r
    exact last_low gap h
  refine throughout (P:=fun a => a=1) r ?_ ?_ 1 rfl h
  · intro x y z w
    have hit := one (read w.2.2.1)
    have bound := w.2.1
    omega
  · rintro _ rfl
    exact last_low gap

theorem longer {α : Type} {L : List α} {s J i d}
    (h : knows L s J i) (le : i ≤ d) : knows L s J d := by
  obtain ⟨r,v⟩ := h
  refine ⟨fun a xs n => r a (xs.take i) n,?_⟩
  intro a xs p
  dsimp only
  rw [List.take_take,Nat.min_eq_left le]
  exact v a xs p

/-- For a given preview length, this is the exact worst-case boundary.
    Lower bounds already defeat the first decision with full length.
    Upper bounds work at every decision without full length. -/
theorem moving (J n d : Nat) :
    (∀ L : List Mark, L.length=n → knows L false J d) ↔
      J ≤ 1 ∨ n ≤ J+1+min d 2 := by
  constructor
  · intro all
    by_cases q : J ≤ 1
    · exact Or.inl q
    right
    apply Nat.le_of_not_gt
    intro bad
    by_cases z : d=0
    · subst d
      have w := all (track (offset false) J n) (by simp [track])
      exact locked (by simp [offset];omega) (by simp [offset];omega) (Or.inr rfl) w
    by_cases small : d=1
    · exact clash (k:=J+1) (r:=0) (by omega) (by omega) (by omega) (by omega)
        (Or.inl rfl) (by omega) (all (row (J+1) n) (by simp [row]))
    exact clash (k:=J+2) (r:=d) (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (by omega) (all (row (J+2) n) (by simp [row]))
  · intro condition L e
    by_cases low : J ≤ 1 ∨ n ≤ J+1
    · exact causal_preview ((boundary false J n).mpr (by simpa [offset] using low) L e) _
    by_cases oneStep : d=1
    · subst d
      exact Window.start_only (Window.enough (by omega) (Or.inl rfl))
    exact longer (i:=2) (Window.start_only (Window.enough (by omega) (Or.inr rfl))) (by omega)

theorem frozen (J n d : Nat) :
    (∀ L : List Mark, L.length=n → knows L true J d) ↔
      J ≤ 2 ∨ n ≤ J+2 := by
  constructor
  · intro all
    by_cases q : J ≤ 2
    · exact Or.inl q
    right
    apply Nat.le_of_not_gt
    intro bad
    have w := all (track (offset true) J n) (by simp [track])
    exact locked (by simp [offset];omega) (by simp [offset];omega) (Or.inl rfl) w
  · intro p L e
    exact causal_preview ((boundary true J n).mpr (by simpa [offset] using p) L e) d

end Trio
