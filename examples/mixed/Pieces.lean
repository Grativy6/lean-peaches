import Menus

namespace Mixed
open ExactCut
variable {m i j k l h : ℕ} {xs ys : List ℕ}

def core (m x : ℕ) := x = m ∨ x = 3*m+1 ∨ x = 1 ∨ x = 4*m ∨ x = 2*m ∨ x = 2*m+1

theorem off_grid (hm : 3 ≤ m) {x : ℕ} (hx : extra m x) : ¬ core m x := by
  unfold extra low high at hx
  unfold core
  omega

theorem in_times {x : ℕ} (n : ℕ) (mem : x ∈ times xs n) : x ∈ xs := by
  induction n with
  | zero => simp [times] at mem
  | succ n ih =>
    rw [times,List.mem_append] at mem
    exact mem.elim ih id

theorem in_clean {x : ℕ} (mem : x ∈ clean m i j k) : core m x := by
  simp only [clean,List.mem_append] at mem
  rcases mem with (u|u)|u
  · have t := in_times _ u
    simp [ordinary] at t
    unfold core
    tauto
  · have t := in_times _ u
    simp [inward] at t
    unfold core
    tauto
  have t := in_times _ u
  simp [reflected] at t
  unfold core
  tauto

theorem in_eight {x y : ℕ} (mem : x ∈ eight m y) : core m x ∨ x = y := by
  unfold eight at mem
  unfold core
  split at mem <;> simp at mem <;> tauto

theorem present {p : ℕ → Prop} (pos : 0 < charge p xs) : ∃ x ∈ xs, p x := by
  classical
  induction xs with
  | nil => simp [charge] at pos
  | cons x xs ih =>
    by_cases h : p x
    · exact ⟨x,List.mem_cons_self,h⟩
    simp [charge,h] at pos
    obtain ⟨y,hy,t⟩ := ih pos
    exact ⟨y,List.mem_cons_of_mem _ hy,t⟩

theorem same_basic (hm : 3 ≤ m) (a : Shape m i j k 0 0 xs) :
    xs.Perm (clean m i j k) := by
  have b := clean_shape hm i j k
  have sub : (clean m i j k).Subperm xs := by
    rw [List.subperm_ext_iff]
    exact fun x hx => (b.overlap a x (in_clean hx)).le
  exact (sub.perm_of_length_le (a.size.trans b.size.symm).le).symm

theorem same_extra (hm : 3 ≤ m) {x : ℕ} (hx : extra m x) (mem : x ∈ xs)
    (a : Shape m i j k l h xs) (b : Shape m i j k l h (clean m i j k ++ eight m x)) :
    xs.Perm (clean m i j k ++ eight m x) := by
  have sub : (clean m i j k ++ eight m x).Subperm xs := by
    rw [List.subperm_ext_iff]
    intro y hy
    have p : core m y ∨ y = x := (List.mem_append.mp hy).elim
      (fun t => Or.inl (in_clean t)) in_eight
    rcases p with h|rfl
    · exact (b.overlap a y h).le
    have off := off_grid hm hx
    have zero := List.count_eq_zero.mpr
      (show y ∉ clean m i j k from fun t => off (in_clean t))
    have count : (eight m y).count y = 1 := by
      unfold core at off
      unfold eight
      split <;> simp (disch := omega)
    rw [List.count_append,zero,count,Nat.zero_add]
    exact List.count_pos_iff.mpr mem
  exact (sub.perm_of_length_le (a.size.trans b.size.symm).le).symm
end Mixed
