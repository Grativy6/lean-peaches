import CyclePrice
namespace PairOrder
abbrev A := Fin 17
def atSlot (xs : List A) (i : Nat) := (xs[i]?).getD 0
def slot (i : Nat) := if i%2=0 then 7-i/2 else 15-i/2
def schedule (xs : List A) (i : Nat) := atSlot xs (slot i)

theorem count (s : Nat → A) (n) (a : A) :
    ((List.range n).map s).count a=Turns.uses s n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.count_append,ih,Turns.uses]
    by_cases e : s n=a
    · simp [e,Counts.unit]
    simp [e,Ne.symm e,Counts.unit]

theorem reorder (xs : List A) (l : xs.length=16) (a : A) :
    Turns.uses (schedule xs) 16 a=xs.count a := by
  have eq : (List.range 16).map (atSlot xs)=xs := by
    apply List.ext_getElem
    · simp [l]
    intro i _ h
    rw [List.getElem_map,List.getElem_range,atSlot,List.getElem?_eq_getElem h]
    rfl
  have g : ((List.range 16).map slot).Perm (List.range 16) := by decide
  have r := (g.map (atSlot xs)).count_eq a
  rw [List.map_map,eq] at r
  rw [← count]
  exact r

def ordered (xs : List A) := ∀ i j, i≤j → j<16 → (atSlot xs i).val ≤ (atSlot xs j).val

theorem gap (xs : List A) (l : xs.length=16) (h : ordered xs)
    (cap : ∀ a, xs.count a≤8) {i} (p : i<8) : (atSlot xs i).val < (atSlot xs (i+8)).val := by
  have u := h i (i+8) (by omega) (by omega)
  apply Nat.lt_of_not_ge
  intro q
  let window := (xs.drop i).take 9
  have size : window.length=9 := by simp [window,l];omega
  have all : window.count (atSlot xs i)=window.length := by
    apply List.count_eq_length.mpr
    intro b e
    obtain ⟨j,v,rfl⟩ := List.mem_iff_getElem.mp e
    have t := h i (i+j) (by omega) (by omega)
    have w := h (i+j) (i+8) (by omega) (by omega)
    have z : atSlot xs (i+j)=window[j] := by
      simp only [window,List.getElem_take,List.getElem_drop]
      rw [atSlot,List.getElem?_eq_getElem (by omega)]
      rfl
    rw [← z]
    exact Fin.ext (Nat.le_antisymm t (Nat.le_trans w q))
  have sub : window.Sublist xs :=
    (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have v := sub.count_le (atSlot xs i)
  have := cap (atSlot xs i)
  omega

def zig (s : Nat → A) :=
  ∀ t, t<8 → (s (2*t)).val<(s (2*t+1)).val

theorem arrange {c : A → Nat} (p : Capacity.feasible 16 c) :
    ∃ s : Nat → A, Turns.legal s 16 ∧ zig s ∧
      ∀ a, 17 ≤ c a + Turns.uses s 16 a := by
  obtain ⟨w,h,b⟩ := (Turns.criterion (by decide : 2≤17) _ _).mpr p
  let ys := (List.range 16).map w
  let cmp := fun a b : A => decide (a.val≤b.val)
  let xs := ys.mergeSort cmp
  have l : xs.length=16 := by simp [xs,ys]
  have sorted : ordered xs := by
    have sorted := List.pairwise_mergeSort (le:=cmp)
      (by intro i j k; simp [cmp];omega) (by intro i j; simp [cmp];omega) ys
    intro i j r v
    by_cases e : i=j
    · subst i;exact Nat.le_refl _
    have g := List.pairwise_iff_getElem.mp sorted i j (by change i<xs.length;omega)
      (by change j<xs.length;omega) (by omega)
    simp only [atSlot,List.getElem?_eq_getElem (show i<xs.length by omega),
      List.getElem?_eq_getElem (show j<xs.length by omega),Option.getD]
    exact of_decide_eq_true g
  have counts : ∀ a, xs.count a=Turns.uses w 16 a :=
    fun a => ((List.mergeSort_perm ys cmp).count_eq a).trans (count w _ _)
  have cap : ∀ a, xs.count a≤8 := by
    intro a
    rw [counts]
    have := Turns.spaced h a
    omega
  have pair : zig (schedule xs) := by
    intro t r
    have g := gap xs l sorted cap (i:=7-t) (by omega)
    unfold schedule slot
    rw [ite_eq_left (by omega),ite_eq_right (by omega),show 2*t/2=t by omega,
      show 15-(2*t+1)/2=7-t+8 by omega]
    exact g
  refine ⟨schedule xs,?_,pair,?_⟩
  · intro t r
    by_cases e : t%2=0
    · have u := pair (t/2) (by omega)
      rw [show 2*(t/2)=t by omega] at u
      exact Fin.ne_of_lt u
    have v := pair (t/2) (by omega)
    have m := sorted (slot (t+1)) (slot (2*(t/2))) (by unfold slot;split <;> split <;> omega)
      (by unfold slot;split <;> omega)
    rw [show 2*(t/2)+1=t by omega] at v
    unfold schedule at v ⊢
    exact Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_le_of_lt m v))
  intro a
  rw [reorder _ l,counts]
  have := b a
  unfold Capacity.demand at this
  omega

end PairOrder
