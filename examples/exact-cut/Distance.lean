import Replies

/-! A pair has to differ in enough still-available positions to pay for
the remaining blanks and both candidates' remaining errors, plus one. -/
namespace MissingReply

variable {Q : Type} (ask : Test Q)

def dist (xs : List Q) (i j : Model) :=
  (xs.filter (fun x => ask x i != ask x j)).length

/-- Allow h future positions after this list. For any specific pair
these future positions can contribute at most h more disagreements. -/
def capacity (h : ℕ) (xs : List Q) (s : Stock) (e : ℕ) :=
  ∀ i j, i ≠ j → 0 < s i → 0 < s j →
    s i + s j + e ≤ dist ask xs i j + 1 + h

abbrev fits := capacity ask 0

theorem dist_head (x : Q) (xs : List Q) (i j : Model) :
    dist ask (x::xs) i j = dist ask xs i j + if ask x i = ask x j then 0 else 1 := by
  by_cases eq : ask x i = ask x j <;> simp [dist,eq]

theorem dist_append (xs ys : List Q) (i j : Model) :
    dist ask (xs ++ ys) i j = dist ask xs i j + dist ask ys i j := by
  simp [dist]

theorem dist_comm (xs : List Q) (i j : Model) : dist ask xs i j = dist ask xs j i := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [dist_head,ih,eq_comm (a:=ask x i)]

theorem fits_perm {xs ys : List Q} (s : Stock) (e : ℕ) (h : xs.Perm ys) :
    fits ask xs s e ↔ fits ask ys s e := by
  have same (i j : Model) : dist ask xs i j = dist ask ys i j :=
    (h.filter (fun x => ask x i != ask x j)).length_eq
  simp only [fits,capacity,same]

theorem finished {s : Stock} (done : resolved s) (xs : List Q) (e : ℕ) :
    fits ask xs s e :=
  fun i j ne a b => (ne (done i j a b)).elim

theorem fits_empty (s : Stock) (e : ℕ) : fits ask [] s e ↔ resolved s := by
  refine ⟨?_,fun h => finished ask h [] e⟩
  intro h i j a b
  by_contra ne
  have t := h i j ne a b
  simp only [dist,List.filter_nil,List.length_nil] at t
  omega

theorem capacity_step (u : ℕ) (x : Q) (xs : List Q) (s : Stock) (e : ℕ) :
    capacity ask u (x::xs) s e ↔
      (0 < e → capacity ask u xs s (e-1)) ∧ ∀ b, capacity ask u xs (revise s (ask x) b) e := by
  constructor
  · intro h
    constructor
    · intro pos i j ne a b
      have t := h i j ne a b
      rw [dist_head] at t
      split at t <;> omega
    · intro b i j ne a c
      unfold revise at *
      have t := h i j ne (by split at a <;> omega) (by split at c <;> omega)
      rw [dist_head] at t
      by_cases eq : ask x i = ask x j
      · rw [ite_eq_left eq] at t
        split_ifs <;> omega
      · rw [ite_eq_right eq] at t
        by_cases left : ask x i = b
        · rw [ite_eq_left left,ite_eq_right (fun eq' => eq (left.trans eq'.symm))]
          rw [ite_eq_right (fun eq' => eq (left.trans eq'.symm))] at c
          omega
        rw [ite_eq_right left] at a ⊢
        split_ifs <;> omega
  · rintro ⟨er,yes⟩ i j ne a b
    rw [dist_head]
    by_cases eq : ask x i = ask x j
    · have t := yes (ask x j) i j ne (by simp [revise,eq,a]) (by simp [revise,b])
      simpa [revise,eq] using t
    rw [ite_eq_right eq]
    by_cases avail : 0 < e
    · have t := er avail i j ne a b
      omega
    by_cases ai : 1 < s i
    · have t := yes (ask x j) i j ne (by simp only [revise,ite_eq_right eq]; omega) (by simp [revise,b])
      simp [revise,eq] at t
      omega
    by_cases bj : 1 < s j
    · have t := yes (ask x i) i j ne (by simp [revise,a]) (by simp only [revise,ite_eq_right (Ne.symm eq)]; omega)
      simp [revise,Ne.symm eq] at t
      omega
    omega

theorem fits_step (x : Q) (xs : List Q) (s : Stock) (e : ℕ) :
    fits ask (x::xs) s e ↔
      (0 < e → fits ask xs s (e-1)) ∧ ∀ b, fits ask xs (revise s (ask x) b) e :=
  capacity_step ask 0 x xs s e

theorem fixed_iff (xs : List Q) (s : Stock) (e : ℕ) :
    exactOn ask xs s e ↔ fits ask xs s e := by
  induction xs generalizing s e with
  | nil => rw [fixed_empty,fits_empty]
  | cons x xs ih => simp only [fixed_step,fits_step,ih]

end MissingReply
