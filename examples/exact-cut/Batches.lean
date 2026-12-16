import Game

/-! All three explanations remain after the initial view. A fixed
batch must separate all three pairs. A binary column can help only two. -/
namespace MissingReply

def start (f : ℕ) : Stock := fun _ => f+1
def gap (e f : ℕ) := e+2*f+1
def fixedCost (e f : ℕ) := (3*gap e f + 1) / 2
def movingCost (e f : ℕ) := e+3*f+2

variable {Q : Type} (ask : Test Q)

theorem three_pairs (xs : List Q) (e f : ℕ) :
    fits ask xs (start f) e ↔
      gap e f ≤ dist ask xs 0 1 ∧ gap e f ≤ dist ask xs 0 2 ∧ gap e f ≤ dist ask xs 1 2 := by
  have g (i j : Model) : start f i + start f j + e ≤ dist ask xs i j + 1 ↔
      gap e f ≤ dist ask xs i j := by unfold start gap; omega
  constructor
  · intro h
    exact ⟨(g 0 1).mp (h 0 1 (by decide) (Nat.succ_pos _) (Nat.succ_pos _)),
      (g 0 2).mp (h 0 2 (by decide) (Nat.succ_pos _) (Nat.succ_pos _)),
      (g 1 2).mp (h 1 2 (by decide) (Nat.succ_pos _) (Nat.succ_pos _))⟩
  · rintro ⟨a,b,c⟩ i j ne _ _
    rw [g]
    have a' := (dist_comm ask xs 0 1) ▸ a
    have b' := (dist_comm ask xs 0 2) ▸ b
    have c' := (dist_comm ask xs 1 2) ▸ c
    fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact a' | exact b' | exact c' | exact (ne rfl).elim

theorem column_sum (xs : List Q) :
    dist ask xs 0 1 + dist ask xs 0 2 + dist ask xs 1 2 ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [dist]
  | cons x xs ih =>
    rw [dist_head,dist_head,dist_head,List.length_cons]
    cases a : ask x 0 <;> cases b : ask x 1 <;> cases c : ask x 2 <;> simp <;> omega

theorem batch_lower {xs : List Q} {e f : ℕ} (fit : fits ask xs (start f) e) :
    fixedCost e f ≤ xs.length := by
  have few := column_sum ask xs
  rw [three_pairs] at fit
  unfold fixedCost
  omega

theorem moving_price [DecidableEq Q] (xs : List Q) (e f h : ℕ) :
    win ask h xs (start f) e ↔ fits ask xs (start f) e ∧ movingCost e f ≤ h := by
  rw [adaptive_iff,resolved_iff]
  simp [start,total,movingCost]
  omega

theorem saving (e f : ℕ) : fixedCost e f = movingCost e f + e/2 := by
  unfold fixedCost gap movingCost
  omega

def balanced (a b c : Q) (d : ℕ) :=
  List.replicate (d/2) a ++ List.replicate ((d+1)/2) b ++ List.replicate ((d+1)/2) c

theorem length_balanced (a b c : Q) (e f : ℕ) :
    (balanced a b c (gap e f)).length = fixedCost e f := by
  simp only [balanced,List.length_append,List.length_replicate,fixedCost]
  have := Nat.mod_add_div (gap e f) 2
  rcases (by omega : gap e f % 2 = 0 ∨ gap e f % 2 = 1) with h|h <;> omega

theorem copies (x : Q) (i j : Model) (n : ℕ) :
    dist ask (List.replicate n x) i j = if ask x i = ask x j then 0 else n := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    rw [List.replicate_succ,dist_head,ih]
    split <;> omega

/-- A representative question singles out its own model by a no answer. -/
def targets (key : Model → Q) := ∀ i j, ask (key i) j = decide (i ≠ j)

theorem balanced_ok {key : Model → Q} (ok : targets ask key) (e f : ℕ) :
    fits ask (balanced (key 0) (key 1) (key 2) (gap e f)) (start f) e := by
  rw [three_pairs]
  unfold targets at ok
  simp only [balanced,dist_append,copies,ok]
  norm_num
  have := Nat.mod_add_div (gap e f) 2
  rcases (by omega : gap e f % 2 = 0 ∨ gap e f % 2 = 1) with h|h <;> omega

end MissingReply
