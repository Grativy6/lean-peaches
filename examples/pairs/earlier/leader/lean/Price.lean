import Draw
namespace TwoDesks
def width (N h : Nat) := if 2*h ≤ N then h else N
def small (N m : Nat) (c : Code) := ∀ i < N, c i < m
def charge (N h : Nat) := (N-1)/width N h + 1
def offer (N k t m : Nat) := ∃ c, small N m c ∧ vote N k t c
def last (c : Code) (u : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if c n = u then n else last c u n

theorem anchor (c : Code) (u N i : Nat) (hi : i < N) (e : c i = u) :
    i ≤ last c u N ∧ last c u N < N ∧ c (last c u N) = u := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [last]
    split
    next h => exact ⟨by omega,by omega,h⟩
    next h =>
      have : i ≠ N := fun d => h (d ▸ e)
      have p := ih (by omega)
      exact ⟨p.1,by omega,p.2.2⟩

/-- Distances h through N-h are forbidden for a label. Fold both short
arcs toward their common anchor. Equal offsets would be N-h apart. -/
def offset (N h a i : Nat) :=
  if 2*h ≤ N then
    if a-i < h then a-i else a-i-(N-h)
  else i
def slot (N h : Nat) (c : Code) (i : Nat) := offset N h (last c (c i) N) i
def packed (N h : Nat) (c : Code) (i : Nat) :=
  c i * width N h + slot N h c i

variable {N h m k t : Nat} {c : Code}

theorem slot_lt (pos : 0 < h) {i : Nat} (hi : i < N) :
    slot N h c i < width N h := by
  obtain ⟨l,r,_⟩ := anchor c (c i) N i hi rfl
  unfold slot offset width
  split <;> (try split) <;> omega

theorem slot_ne (g : tight N h c) {i j : Nat} (l : i < j) (r : j < N)
    (e : c i = c j) : slot N h c i ≠ slot N h c j := by
  obtain ⟨w,wn,wx⟩ := anchor c (c j) N j r rfl
  have clash := g i j l r e
  have left := g i (last c (c j) N) (by omega) wn (e.trans wx.symm)
  unfold slot offset
  rw [e]
  split <;> (try split) <;> (try split) <;> omega

theorem increment {i j : Nat} (s : slot N h c i < width N h) (l : c i < c j) :
    packed N h c i < packed N h c j := by
  have b := Nat.mul_le_mul_right (width N h) l
  rw [Nat.succ_mul] at b
  unfold packed
  omega

theorem inject (pos : 0 < h) (g : tight N h c) {i j : Nat} (l : i < j) (r : j < N) :
    packed N h c i ≠ packed N h c j := by
  rcases Nat.lt_trichotomy (c i) (c j) with f|e|b
  · exact Nat.ne_of_lt (increment (slot_lt (c := c) pos (by omega : i < N)) f)
  · have ne := slot_ne g l r e
    unfold packed
    rw [e]
    omega
  · exact (Nat.ne_of_lt (increment (slot_lt (c := c) pos r) b)).symm

theorem lower (nonempty : 0 < N) (pos : 0 < h) (g : tight N h c) (fit : small N m c) :
    N ≤ m * width N h := by
  have bound (i : Fin N) : packed N h c i.val < m * width N h := by
    have b := Nat.mul_le_mul_right (width N h) (fit i.val i.isLt)
    rw [Nat.succ_mul] at b
    have := slot_lt (c := c) pos i.isLt
    unfold packed
    omega
  let f : Fin N → Fin (m * width N h) := fun i => ⟨_,bound i⟩
  have inj : BlindReview.Spaced N f := by
    intro i j lt eq
    exact (inject pos g lt j.isLt (congrArg Fin.val eq)).elim
  have z := BlindReview.lower_bound nonempty (Nat.le_refl _) f inj
  rwa [Nat.div_self nonempty, Nat.mul_one] at z

theorem wide (nonempty : 0 < N) (pos : 0 < h) : 0 < width N h := by
  unfold width
  split <;> omega

theorem consecutive (nonempty : 0 < N) (pos : 0 < h) :
    tight N h (fun i => i / width N h) := by
  intro i j l r e
  have b := BlindReview.same_bucket (wide nonempty pos) e
  unfold width at b
  split at b <;> omega

theorem vote_price (room : k+t < N) (pos : 0 < k) :
    offer N k t m ↔ N ≤ m * width N (N-(k+t)) := by
  have hp : 0 < N-(k+t) := by omega
  constructor
  · rintro ⟨c,b,s⟩
    exact lower (by omega) hp ((vote_iff room pos).mp s) b
  · intro e
    refine ⟨_,?_,(vote_iff room pos).mpr (consecutive (by omega) hp)⟩
    intro i l
    exact (Nat.div_lt_iff_lt_mul (wide (by omega : 0 < N) hp)).mpr (Nat.lt_of_lt_of_le l e)

theorem vote_min (room : k+t < N) (pos : 0 < k) :
    offer N k t m ↔ charge N (N-(k+t)) ≤ m := by
  rw [vote_price room pos]
  have w := wide (show 0 < N by omega) (show 0 < N-(k+t) by omega)
  unfold charge
  rw [← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul w]
  omega
end TwoDesks
