import VerifiedBands
namespace Window.Turn

instance (k p d : ℕ) (F : Tape) (l u x : ℤ) : Decidable (Inside k p d F l u x) := by
  unfold Inside;infer_instance

def Stays (k p d : ℕ) (F : Tape) (l u : ℤ) (N : ℕ) :=
  ∀ n≥N, Inside k p d F l u (shift k n)

theorem first_row {k p d a : ℕ} {F : Tape} {l u : ℤ}
    (yes : ∀ {n}, a+1≤n → Inside k p d F l u (shift k n))
    (no : ¬Inside k p d F l u (shift k a)) (N : ℕ) :
    Stays k p d F l u N ↔ a+1≤N :=
  ⟨fun h => le_of_not_gt fun m => no (h a (by omega)), fun t _ e => yes (t.trans e)⟩

set_option maxHeartbeats 900000 in
theorem previous :
    ¬Inside 16 16 1 line 17 18 (shift 16 1700) ∧
    ¬Inside 23 23 2 line 3696 3697 (shift 23 80727) ∧
    ¬Inside 16 8 1 second 3360 3361 (shift 16 47311) ∧
    ¬Inside 16 4 1 fourth 5053440 5053441 (shift 16 53189132) ∧
    ¬Inside 16 2 1 eighth (-1483659018241) (-1483659018240) (shift 16 52691639992342) :=
  by decide +kernel

theorem sharp16 (N : ℕ) : Stays 16 16 1 line 17 18 N ↔ 1701≤N :=
  first_row (a:=1700) from16 previous.1 N

theorem sharp23 (N : ℕ) : Stays 23 23 2 line 3696 3697 N ↔ 80728≤N :=
  first_row (a:=80727) from23 previous.2.1 N

theorem sharp8 (N : ℕ) : Stays 16 8 1 second 3360 3361 N ↔ 47312≤N :=
  first_row (a:=47311) from8 previous.2.2.1 N

theorem sharp4 (N : ℕ) : Stays 16 4 1 fourth 5053440 5053441 N ↔ 53189133≤N :=
  first_row (a:=53189132) from4 previous.2.2.2.1 N

theorem sharp2 (N : ℕ) :
    Stays 16 2 1 eighth (-1483659018241) (-1483659018240) N ↔ 52691639992343≤N :=
  first_row (a:=52691639992342) from2 previous.2.2.2.2 N

end Window.Turn
