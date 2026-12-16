import WholePasses

/-! A list of questions is fixed in advance. Repetitions are separate
reply positions. We use the number of occurrences, ignoring order. -/
namespace Mixed
open ExactCut Seven MissingReply

variable {m e f : ℕ} {xs : List ℕ} {p q : ℕ → Prop}

theorem single (x : ℕ) (ys : List ℕ) : charge (fun y => y = x) ys = ys.count x := by
  classical
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [charge,ih,List.count_cons]
    by_cases h : y = x <;> simp [h]

theorem mono (h : ∀ x, p x → q x) (ys : List ℕ) : charge p ys ≤ charge q ys := by
  classical
  induction ys with
  | nil => exact le_rfl
  | cons x ys ih =>
    rw [charge,charge]
    specialize h x
    split_ifs <;> first | omega | tauto

theorem add (h : ∀ x, p x → ¬ q x) (ys : List ℕ) :
    charge (fun x => p x ∨ q x) ys = charge p ys + charge q ys := by
  classical
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    simp only [charge,ih]
    specialize h x
    split_ifs <;> first | omega | tauto

theorem bound (p : ℕ → Prop) (ys : List ℕ) : charge p ys ≤ ys.length := by
  classical
  induction ys with
  | nil => exact le_rfl
  | cons x ys ih => rw [charge,List.length_cons]; split <;> omega

theorem split_count (x : ℕ) (h : ¬p x) (ys : List ℕ) :
    charge (fun y => y = x ∨ p y) ys = ys.count x + charge p ys := by
  rw [add (by rintro a rfl;exact h),single]

theorem absent (h : charge p xs = xs.length) {x : ℕ} (out : ¬p x) : xs.count x = 0 := by
  have t := (split_count x out xs).symm.trans_le (bound _ _)
  omega

theorem from_pair (hm : 2 ≤ m) (ok : solves m (m+1) xs e f)
    (i : Model) (ne : i ≠ 2) (u v : ℕ) (hu : u+(m+1) ≤ 4*m) (hv : v+(m+1) ≤ 4*m)
    (h : ∀ x, ¬(x ∈ atCut m i u (m+1) ↔ x ∈ atCut m 2 v (m+1)) → p x) :
    gap e f ≤ charge p xs :=
  pay hm ok ⟨i,u,v,ne,hu,hv,h⟩

def low (m x : ℕ) := (2 ≤ x ∧ x < m) ∨ (m+2 ≤ x ∧ x < 2*m)
def high (m x : ℕ) := (2*m+2 ≤ x ∧ x < 3*m) ∨ (3*m+2 ≤ x ∧ x < 4*m)
def first (m x : ℕ) := x = 1 ∨ x = 2*m ∨ high m x
def last (m x : ℕ) := x = 4*m ∨ x = 2*m+1 ∨ low m x
def north (m x : ℕ) := x = m ∨ x = 3*m
def south (m x : ℕ) := x = 3*m+1 ∨ x = m+1
def used (m x : ℕ) := first m x ∨ last m x ∨ north m x ∨ south m x

theorem total (hm : 3 ≤ m) (ys : List ℕ) :
    charge (used m) ys =
      charge (first m) ys + (charge (last m) ys +
        (charge (north m) ys + charge (south m) ys)) := by
  unfold used
  rw [add,add,add]
  · unfold north south; intros; omega
  · unfold last low north south; intros; omega
  unfold first last north south high low
  intros; omega

theorem unpack (hm : 3 ≤ m) (ys : List ℕ) :
    charge (first m) ys = ys.count 1 + (ys.count (2*m) + charge (high m) ys) ∧
    charge (last m) ys = ys.count (4*m) + (ys.count (2*m+1) + charge (low m) ys) ∧
    charge (north m) ys = ys.count m + ys.count (3*m) ∧
    charge (south m) ys = ys.count (3*m+1) + ys.count (m+1) := by
  unfold first last north south
  refine ⟨?_,?_,?_,?_⟩
  · rw [split_count,split_count] <;> unfold high <;> omega
  · rw [split_count,split_count] <;> unfold low <;> omega
  · rw [split_count,single];omega
  rw [split_count,single];omega
end Mixed
