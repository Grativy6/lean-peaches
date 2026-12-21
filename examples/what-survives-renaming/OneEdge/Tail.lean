import OneEdge.Separate

/-!
# Two cores with a common extendible tail

Both cores have five vertices and diameter two. Port 4 joins the first
vertex of a path indexed by 0 through k. The last path vertex is the fork.
The two tips may be joined. The order is k+8.
-/
namespace OneEdge.Cut.Tail
open SimpleGraph Finset
open scoped Classical

abbrev C := Fin 5
abbrev I (k : ℕ) := Fin (k+1)
abbrev W (k : ℕ) := C ⊕ I k ⊕ Bool
variable {k : ℕ}
abbrev c (v : C) : W k := .inl v
abbrev p (v : I k) : W k := .inr (.inl v)
abbrev t (b : Bool) : W k := .inr (.inr b)

def core (s : Bool) (x : C) : Finset C :=
  match x.val with
  | 0 => if s then {1,2,4} else {1,2,3}
  | 1 => if s then {0,2,3} else {0,4}
  | 2 => if s then {0,1,3} else {0,3}
  | 3 => if s then {1,2,4} else {0,2,4}
  | _ => if s then {0,3} else {1,3}

def edge (s b : Bool) : W k → W k → Prop
  | .inl x, .inl y => y ∈ core s x
  | .inl x, .inr (.inl i) | .inr (.inl i), .inl x => x = 4 ∧ i.val = 0
  | .inr (.inl i), .inr (.inl j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inr (.inl i), .inr (.inr _) | .inr (.inr _), .inr (.inl i) => i.val = k
  | .inr (.inr x), .inr (.inr y) => b = true ∧ x ≠ y
  | _, _ => False

def net (k : ℕ) (s b : Bool) : SimpleGraph (W k) where
  Adj := edge s b
  symm := ⟨by
    rintro (x|i|u) (y|j|v) <;> simp only [edge]
    · exact (show ∀ s x y, y ∈ core s x → x ∈ core s y by decide) s x y
    all_goals first | exact id | exact Or.symm | exact fun h => ⟨h.1,h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x|i|u)
    · exact (show ∀ s x, x ∉ core s x by decide) s x
    · simp [edge]
    · simp [edge]⟩

theorem size (k : ℕ) : Fintype.card (W k) = k + 8 := by
  simp [W,C,I,Fintype.card_sum]
  omega

def cd (s : Bool) (o x : C) : ℕ := if o = x then 0 else if x ∈ core s o then 1 else 2

def level (s : Bool) (o : C) : W k → ℕ
  | .inl x => cd s o x
  | .inr (.inl i) => cd s o 4 + 1 + i.val
  | .inr (.inr _) => cd s o 4 + 2 + k

variable (s b : Bool)
theorem descend (o : C) (v : W k) (ne : v ≠ c o) :
    ∃ w, (net k s b).Adj v w ∧ level s o w < level s o v := by
  rcases v with x|i|u
  · have h : ∀ s o x, x ≠ o → ∃ y ∈ core s x, cd s o y < cd s o x := by decide
    obtain ⟨y,hy,lt⟩ := h s o x (fun eq => ne (by rw [eq]))
    exact ⟨c y,hy,lt⟩
  · by_cases hi : i.val = 0
    · exact ⟨c 4,⟨rfl,hi⟩,by simp [level,hi]⟩
    · let j : I k := ⟨i.val-1,by omega⟩
      exact ⟨p j,Or.inr (show j.val + 1 = i.val by simp [j,Nat.sub_add_cancel (by omega : 1 ≤ i.val)]),
        by simp only [level,j]; omega⟩
  · exact ⟨p (Fin.last k),rfl,by simp [level]⟩

theorem conn (k : ℕ) : (net k s b).Connected :=
  labelConnected _ (c 0) (level s 0) (descend s b 0)

theorem depth (o : C) (v : W k) : (net k s b).dist (c o) v = level s o v := by
  apply labelExact (conn s b k) (c o) (level s o) (by simp [level,cd]) _ (descend s b o) v
  have h : ∀ s o x y, y ∈ core s x → cd s o x ≤ cd s o y + 1 := by decide
  rintro (x|i|u) (y|j|w) e
  all_goals simp only [net,edge] at e
  all_goals simp only [level]
  · exact h s o x y e
  all_goals first | contradiction | omega | (rw [e.1]; omega)

end OneEdge.Cut.Tail
