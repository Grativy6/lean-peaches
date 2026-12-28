import Seventeenth

namespace SplitTicket
open Window.Prefix Window.K

-- A read of K low bits is enough to compare nearby zeros. The two
-- lists in the next lemma will hold weighted residues from disjoint tests.
def walk : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | _+1, [], _, _ => true
  | _+1, _::_, [], _ => true
  | k+1, x::xs, y::ys, d =>
    if x ≤ y then decide (x+d ≤ y) && walk k xs (y::ys) d else walk k (x::xs) ys d

theorem walked {A B : List ℕ} {k d : ℕ} (a : A.Pairwise (· ≤ ·)) (b : B.Pairwise (· ≤ ·))
    (ok : walk k A B d=true) :
    ∀ x ∈ A, ∀ y ∈ B, x≤y → x+d≤y := by
  induction k generalizing A B with
  | zero => simp [walk] at ok
  | succ k ih =>
    cases A with
    | nil => simp
    | cons u us =>
      cases B with
      | nil => simp
      | cons v vs =>
        have U := List.pairwise_cons.mp a
        have V := List.pairwise_cons.mp b
        rw [walk] at ok
        intro x hx y hy le
        split at ok
        · obtain ⟨e,g⟩ := Bool.and_eq_true _ _ |>.mp ok
          have u0 := of_decide_eq_true e
          rcases List.mem_cons.mp hx with rfl|hx
          · rcases List.mem_cons.mp hy with rfl|hy
            · exact u0
            exact u0.trans (V.1 _ hy)
          exact ih U.2 b g x hx y hy le
        · rename_i e
          rcases List.mem_cons.mp hy with rfl|hy
          · rcases List.mem_cons.mp hx with rfl|hx
            · contradiction
            · exact (e ((U.1 _ hx).trans le)).elim
          exact ih a V.2 ok x hx y hy le

-- Structural fuel keeps the computation reducible by both Lean readers.
-- We check ordering separately, so an early stop never proves a bad gap.
def weave : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | k+1, x::xs, y::ys =>
      if x ≤ y then x::weave k xs (y::ys) else y::weave k (x::xs) ys
theorem joined (k : ℕ) (xs ys : List ℕ) (t : ℕ) :
    t ∈ weave k xs ys ↔ t ∈ xs ∨ t ∈ ys := by
  induction k generalizing xs ys with
  | zero => simp [weave]
  | succ k ih =>
    cases xs with
    | nil => simp [weave]
    | cons x xs =>
      cases ys with
      | nil => simp [weave]
      | cons y ys =>
        rw [weave]
        split <;> simp only [List.mem_cons,ih] <;> tauto

def arrange : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | k+1, xs =>
     if xs.length ≤ 1 then xs else
     let n := xs.length / 2
     weave xs.length (arrange k (xs.take n)) (arrange k (xs.drop n))

theorem content (k : ℕ) (xs : List ℕ) (x : ℕ) : x ∈ arrange k xs ↔ x ∈ xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [arrange]
    split
    · rfl
    · simp only [joined,ih,←List.mem_append,List.take_append_drop]

def order (A : List ℕ) := arrange 10 A
def ascending : List ℕ → Bool
  | [] => true
  | x::xs => decide (x ≤ xs.headD x) && ascending xs

theorem sorted (A : List ℕ) (h : ascending A = true) : A.Pairwise (· ≤ ·) := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    rw [ascending,Bool.and_eq_true,decide_eq_true_eq] at h
    have a := ih h.2
    refine List.pairwise_cons.mpr ⟨?_,a⟩
    intro t ht
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have r : x ≤ y := h.1
      rcases List.mem_cons.mp ht with rfl|m
      · exact r
      · exact r.trans ((List.pairwise_cons.mp a).1 t m)

def apart (P d : ℕ) (A B : List ℕ) :=
  let u := order A
  let v := order B
  (ascending u && ascending v) &&
    (u.all (fun x => decide (x+d ≤ v.headD 0+P)) && walk (1+u.length+v.length) u v d)

theorem below {P d x y z : ℕ} {A B : List ℕ} (check : apart P d A B = true)
    (hx : x ∈ A) (hy : y ∈ B) (range : y<P) (rel : x+z ≡ y [MOD P]) : d ≤ z := by
  simp only [apart,Bool.and_eq_true] at check
  have a := sorted _ check.1.1
  have b := sorted _ check.1.2
  have h : x ∈ order A := (content ..).mpr hx
  have j : y ∈ order B := (content ..).mpr hy
  obtain ⟨L,T⟩ := check.2
  have u := of_decide_eq_true (List.all_eq_true.mp L x h)
  have v : (order B).headD 0 ≤ y := by
    cases E : order B with
    | nil => rw [E] at j;contradiction
    | cons w ws =>
      rw [E] at b j
      rcases List.mem_cons.mp j with rfl|j
      · exact le_rfl
      · exact (List.pairwise_cons.mp b).1 _ j
  by_contra! lt
  have one : x+z ≤ y := rel.le_of_lt_add (by omega)
  have two : y ≤ x+z := rel.symm.le_of_lt_add (by omega)
  have := walked a b T x h y j (by omega)
  omega

end SplitTicket
