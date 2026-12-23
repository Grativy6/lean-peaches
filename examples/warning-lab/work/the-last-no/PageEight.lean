import LastStep

namespace LastStep
open EarnedShelf.Gremlin

-- Fix the first seven letters before choosing further positions.
def Prefix (a : Text) := ∀ i, 1≤i → i≤7 → a i=pattern i

def Boundary (a : Text) := norm (a 8)=' '

def Plan (n : Nat) (see : List Nat) :=
  ∀ a b : Text, Prefix a → Prefix b → Agrees a b see → (Has n a ↔ Has n b)

theorem letters {i : Nat} (small : i<9) :
    norm (pattern i)=pattern i ∧ norm 'x'≠pattern i ∧
    (pattern i='g' → i=1) ∧ (pattern i=' ' → i=0 ∨ i=8) := by
  have t : ∀ j : Fin 9, norm (pattern j.val)=pattern j.val ∧ norm 'x'≠pattern j.val ∧
      (pattern j.val='g' → j.val=1) ∧ (pattern j.val=' ' → j.val=0 ∨ j.val=8) := by decide
  exact t ⟨i,small⟩

variable {a b : Text} {n i s : Nat} {see : List Nat}

theorem one_word (lo : 8≤n) (h : Prefix a) (edge : Boundary a) : Has n a := by
  refine ⟨0,by omega,?_⟩
  intro d hd
  rw [Nat.zero_add]
  by_cases e : d=0
  · subst d;rfl
  rw [cell,ite_eq_left (by omega)]
  by_cases last : d=8
  · subst d;exact edge
  rw [h d (by omega) (by omega),(letters hd).1]

theorem starts_late (lo : 8≤n) (h : Prefix a) (edge : ¬Boundary a) (hit : Occurs n a s) :
    9≤s := by
  obtain ⟨lt,v⟩ := hit
  by_cases z : s=0
  · subst s
    have u := v 8 (by decide)
    rw [Nat.zero_add,cell,ite_eq_left (by omega)] at u
    exact (edge u).elim
  have at0 := v 0 (by decide)
  rw [Nat.add_zero,cell,ite_eq_left (by omega)] at at0
  change norm (a s)=' ' at at0
  by_cases low : s≤7
  · rw [h _ (by omega) low,(letters (by omega : s < 9)).1] at at0
    have := (letters (by omega : s < 9)).2.2.2 at0
    omega
  by_cases v : s=8
  · subst s;exact (edge at0).elim
  omega

theorem short (lo : 8≤n) (hi : n≤15) (h : Prefix a) : Has n a ↔ Boundary a := by
  refine ⟨?_,one_word lo h⟩
  rintro ⟨s,hit⟩
  apply Classical.byContradiction
  intro edge
  have := starts_late lo h edge hit
  have := hit.1
  omega

def quiet (i : Nat) : Char := if i≤7 then pattern i else 'x'
def alter (a : Text) (i : Nat) (c : Char) : Text := fun j => if j=i then c else a j

theorem quiet_prefix : Prefix quiet := fun _ _ l => ite_eq_left l

theorem alter_prefix (h : Prefix a) (high : 8≤i) (c : Char) : Prefix (alter a i c) := by
  intro j lo hi
  rw [alter,ite_eq_right (by omega),h j lo hi]

theorem quiet_no (lo : 8≤n) : ¬Has n quiet := by
  rintro ⟨s,hit⟩
  have h := starts_late lo quiet_prefix (by unfold Boundary;decide) hit
  have v := hit.2 1 (by decide)
  have := hit.1
  rw [cell,ite_eq_left (by omega),quiet,ite_eq_right (by omega)] at v
  exact (letters (by decide : 1<9)).2.1 v

theorem must_eight (lo : 8≤n) (plan : Plan n see) : 8∈see := by
  apply Classical.byContradiction
  intro no
  let b := alter quiet 8 ' '
  have p := alter_prefix quiet_prefix (i:=8) (by decide) ' '
  have eq : Agrees quiet b see := by
    intro j mem
    exact ite_eq_right (by intro e;exact no (e ▸ mem))
  exact quiet_no lo ((plan quiet b quiet_prefix p eq).mpr (one_word lo p (by unfold Boundary;decide)))

end LastStep
