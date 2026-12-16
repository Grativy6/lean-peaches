import Pieces

namespace Mixed
open ExactCut MissingReply

/-- Equalities of schedules here are up to permutation of the questions,
with the corresponding permutation of the answers. -/
def built (m g : ℕ) (xs : List ℕ) :=
  (∃ i j k, i+j+k = g ∧ xs.Perm (clean m i j k)) ∨
  (∃ i j k x, extra m x ∧ i+j+k+2 = g ∧ xs.Perm (clean m i j k ++ eight m x))

variable {m i j k g e f x : ℕ} {xs : List ℕ}

theorem with_low (hm : 3 ≤ m) (hx : low m x) (i j k : ℕ) :
    Shape m i j k 1 0 (clean m i j k ++ eight m x) :=
  (clean_shape hm i j k).plus (eight_low hm hx)

theorem with_high (hm : 3 ≤ m) (hx : high m x) (i j k : ℕ) :
    Shape m i j k 0 1 (clean m i j k ++ eight m x) :=
  (clean_shape hm i j k).plus (eight_high hm hx)

theorem fit (hm : 3 ≤ m) (h : built m g xs) : Rule m g xs := by
  rcases h with ⟨i,j,k,rfl,perm⟩|⟨i,j,k,x,l|r,rfl,perm⟩
  · exact ((clean_shape hm i j k).perm perm.symm).rule
  · exact ((with_low hm l i j k).perm perm.symm).rule
  exact ((with_high hm r i j k).perm perm.symm).rule

theorem split_blocks (hm : 5 ≤ m) (ok : solves m (m+1) xs e f)
    (len : xs.length = 4*gap e f) (small : gap e f ≤ 3) : built m (gap e f) xs := by
  have size : 3 ≤ m := by omega
  have spare := (one_spare hm ok (tight size ok len) small).1
  rw [extra_count] at spare
  obtain ⟨i,j,k,sum,form⟩ := (necessary hm small ok len).weights
  by_cases l : charge (low m) xs = 1
  · have h : charge (high m) xs = 0 := by omega
    rw [l,h] at form
    obtain ⟨x,mem,hx⟩ := present (show 0 < charge (low m) xs by omega)
    exact Or.inr ⟨i,j,k,x,Or.inl hx,by omega,
      same_extra size (Or.inl hx) mem form (with_low size hx i j k)⟩
  have ll : charge (low m) xs = 0 := by omega
  by_cases h : charge (high m) xs = 1
  · rw [ll,h] at form
    obtain ⟨x,mem,hx⟩ := present (show 0 < charge (high m) xs by omega)
    exact Or.inr ⟨i,j,k,x,Or.inr hx,by omega,
      same_extra size (Or.inr hx) mem form (with_high size hx i j k)⟩
  have hh : charge (high m) xs = 0 := by omega
  rw [ll,hh] at form
  exact Or.inl ⟨i,j,k,by omega,same_basic size form⟩

theorem decomposition (hm : 5 ≤ m) (small : gap e f ≤ 3) :
    (solves m (m+1) xs e f ∧ xs.length = 4*gap e f) ↔ built m (gap e f) xs :=
  ⟨fun h => split_blocks hm h.1 h.2 small,fun h =>
    (classify hm small).mpr (fit (by omega) h)⟩

theorem twelve (xs : List ℕ) :
    (solves 16 17 xs 0 1 ∧ xs.length = 12) ↔ built 16 3 xs :=
  decomposition (m:=16) (by decide) (by decide)

theorem eight_questions (xs : List ℕ) :
    (solves 16 17 xs 1 0 ∧ xs.length = 8) ↔ built 16 2 xs :=
  decomposition (m:=16) (by decide) (by decide)
end Mixed
