import PageEight

namespace LastStep
open EarnedShelf.Gremlin

variable {a b : Text} {n i s : Nat} {see : List Nat}

-- Put exactly one padded match at offset s. Position 8 is x.
def laterText (s : Nat) : Text := fun i =>
  if i≤7 then pattern i else if s≤i ∧ i≤s+8 then pattern (i-s) else 'x'

theorem later_prefix (s : Nat) : Prefix (laterText s) := fun _ _ t => ite_eq_left t

theorem later_yes (lo : 9≤s) (hi : s+7≤n) : Has n (laterText s) := by
  refine ⟨s,by omega,?_⟩
  intro j lt
  by_cases bound : s+j≤n
  · rw [cell,ite_eq_left (by omega),laterText,ite_eq_right (by omega),ite_eq_left (by omega),
      Nat.add_sub_cancel_left,(letters lt).1]
  · rw [cell,ite_eq_right (by omega),show j=8 by omega]
    rfl

theorem later_no (lo : 9≤s) (hi : s+7≤n) (l : s≤i) (r : i≤s+7) :
    ¬Has n (alter (laterText s) i 'x') := by
  let b := alter (laterText s) i 'x'
  have pref : Prefix b := alter_prefix (later_prefix _) (by omega) _
  have neg : ¬Boundary b := by
    unfold Boundary b
    rw [alter,ite_eq_right (by omega),laterText,ite_eq_right (by decide),ite_eq_right (by omega)]
    decide
  rintro ⟨t,hit⟩
  have high := starts_late (by omega) pref neg hit
  have bound := hit.1
  have g := hit.2 1 (by decide)
  rw [cell,ite_eq_left (by omega),alter] at g
  by_cases wrong : t+1=i
  · rw [ite_eq_left wrong] at g
    exact (letters (by decide : 1<9)).2.1 g
  rw [ite_eq_right wrong,laterText,ite_eq_right (by omega)] at g
  by_cases inside : s≤t+1 ∧ t+1≤s+8
  · rw [ite_eq_left inside,(letters (by omega : t+1-s < 9)).1] at g
    have only := (letters (by omega : t+1-s < 9)).2.2.1 g
    have st : t=s := by omega
    subst t
    have miss := hit.2 (i-s) (by omega)
    rw [Nat.add_sub_of_le l,cell,ite_eq_left (by omega),alter,ite_eq_left rfl] at miss
    exact (letters (by omega : i-s < 9)).2.1 miss
  · rw [ite_eq_right inside] at g
    exact (letters (by decide : 1<9)).2.1 g

theorem tail_needed (long : 16≤n) (plan : Plan n see)
    (lo : 9≤i) (hi : i≤n) : i∈see := by
  apply Classical.byContradiction
  intro no
  let s := max 9 (i-7)
  have a : 9≤s := Nat.le_max_left _ _
  have b : s+7≤n := by unfold s;omega
  have same : Agrees (laterText s) (alter (laterText s) i 'x') see := by
    intro j mem
    exact ite_eq_right (by intro e;exact no (e ▸ mem))
  have e := plan _ _ (later_prefix s) (alter_prefix (later_prefix s) (by omega : 8≤i) _) same
  exact later_no a b (by unfold s;omega : s≤i) (by unfold s;omega)
    (e.mp (later_yes a b))

theorem copy_read (pa : Prefix a) (pb : Prefix b)
    (cover : ∀ j, 8≤j → j≤n → j∈see) (eq : Agrees a b see)
    (hit : Has n a) : Has n b := by
  obtain ⟨t,h,yes⟩ := hit
  refine ⟨t,h,?_⟩
  intro j lt
  rw [←yes _ lt,cell,cell]
  split
  · by_cases low : t+j≤7
    · rw [pa _ (by omega) low,pb _ (by omega) low]
    · rw [eq _ (cover _ (by omega) (by omega))]
  · rfl

theorem exact_plan (lo : 8≤n) :
    Plan n see ↔ 8∈see ∧ (16≤n → ∀ j, 9≤j → j≤n → j∈see) := by
  refine ⟨fun p => ⟨must_eight lo p,fun large _ => tail_needed large p⟩,?_⟩
  rintro ⟨first,others⟩ a b ha hb eq
  by_cases large : 16≤n
  · have cover : ∀ j, 8≤j → j≤n → j∈see := by
      intro j l h
      by_cases e : j=8
      · rwa [e]
      exact others large j (by omega) h
    exact ⟨copy_read ha hb cover eq,copy_read hb ha cover (fun j mem => (eq j mem).symm)⟩
  · rw [short lo (by omega) ha,short lo (by omega) hb,Boundary,Boundary,eq 8 first]

theorem seven_already : Plan 7 [] := by
  have yes (a : Text) (h : Prefix a) : Has 7 a := by
    refine ⟨0,by decide,?_⟩
    intro j le
    rw [Nat.zero_add,cell]
    split
    · rw [h j (by omega) (by omega),(letters le).1]
    · rcases (by omega : j=0 ∨ j=8) with rfl|rfl <;> rfl
  intro a b h g _
  exact iff_of_true (yes _ h) (yes _ g)

theorem endpoints : Plan 15 [8] ∧ ¬Plan 16 [8] := by
  constructor
  · rw [exact_plan (by decide : 8≤15)]
    simp
  · intro h
    have := tail_needed (by decide : 16≤16) h (by decide : 9≤9) (by decide)
    simp at this

end LastStep
