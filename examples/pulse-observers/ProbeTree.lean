import SourceRead
import Which

/- A finite decision tree over an undisturbed real level. A comparison
   has a chosen threshold and nonnegative fee. The certificate is local
   to a visited comparison. The path pays every fee it visits. -/
noncomputable section
namespace ProbeTree
open ExamplePrice

structure Test where
  mark : ℝ
  fee : ℝ
  nonneg : 0 ≤ fee

def bit (p : Test) (x : ℝ) : Bool := decide (p.mark < x)
def clear (p : Test) (x : ℝ) : Prop := noise ≤ p.fee * (x - p.mark)^2

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | ask : Test → Tree α → Tree α → Tree α

variable {α β : Type}

def next {γ : Sort _} (p : Test) (x : ℝ) (l r : γ) := if bit p x then r else l

def eval : Tree α → ℝ → α
  | .leaf a, _ => a
  | .ask p l r, x => next p x (eval l x) (eval r x)

def fees : Tree α → ℝ → ℝ
  | .leaf _, _ => 0
  | .ask p l r, x => p.fee + next p x (fees l x) (fees r x)

def ok : Tree α → ℝ → Prop
  | .leaf _, _ => True
  | .ask p l r, x => clear p x ∧ next p x (ok l x) (ok r x)

def trail : Tree α → ℝ → List Bool
  | .leaf _, _ => []
  | .ask p l r, x => bit p x :: next p x (trail l x) (trail r x)

def depth : Tree α → ℕ
  | .leaf _ => 0
  | .ask _ l r => max (depth l) (depth r) + 1

def relabel (f : α → β) : Tree α → Tree β
  | .leaf a => .leaf (f a)
  | .ask p l r => .ask p (relabel f l) (relabel f r)

theorem map_eval (f : α → β) (t : Tree α) (x : ℝ) :
    eval (relabel f t) x = f (eval t x) := by
  induction t with
  | leaf => rfl
  | ask p l r L R =>
    simp only [relabel,eval,next,L,R]
    split <;> rfl

theorem map_fees (f : α → β) (t : Tree α) (x : ℝ) :
    fees (relabel f t) x = fees t x := by
  induction t <;> simp_all [relabel,fees]

theorem map_ok (f : α → β) (t : Tree α) (x : ℝ) :
    ok (relabel f t) x ↔ ok t x := by
  induction t with
  | leaf => rfl
  | ask p l r L R =>
    rw [relabel,ok,ok,propext L,propext R]

theorem map_trail (f : α → β) (t : Tree α) (x : ℝ) :
    trail (relabel f t) x = trail t x := by
  induction t <;> simp_all [relabel,trail]

theorem map_depth (f : α → β) (t : Tree α) :
    depth (relabel f t) = depth t := by
  induction t <;> simp_all [relabel,depth]

theorem nonneg (t : Tree α) (x : ℝ) : 0 ≤ fees t x := by
  induction t with
  | leaf => exact le_rfl
  | ask p l r L R =>
    rw [fees,next]
    apply add_nonneg p.nonneg
    split
    · exact R
    · exact L

theorem same_trail (t : Tree α) {x y : ℝ} (h : trail t x = trail t y) :
    eval t x = eval t y ∧ fees t x = fees t y := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | ask p l r L R =>
    simp only [trail,List.cons.injEq] at h
    obtain ⟨b,a⟩ := h
    simp only [eval,fees,next,b] at a ⊢
    by_cases useR : bit p y = true <;> simp [useR] at a ⊢
    · exact R a
    · exact L a

theorem never_at_mark {p : Test} {x : ℝ} (hx : clear p x) : x ≠ p.mark := by
  rintro rfl
  simp [clear] at hx
  linarith [Leaky.currency.2.2.1]

theorem ordered_cut {p : Test} {x y : ℝ} (l : bit p x = false)
    (r : bit p y = true) (hx : clear p x) (hy : clear p y) :
    Meter.Meets noise p.fee x y p.mark := by
  have a : x ≤ p.mark := le_of_not_gt (of_decide_eq_false l)
  have b : p.mark < y := of_decide_eq_true r
  exact ⟨lt_of_le_of_ne a (never_at_mark hx),b,by rw [sub_sq_comm];exact hx,hy⟩

theorem bit_cost {p : Test} {x y : ℝ} (hx : clear p x) (hy : clear p y)
    (change : bit p x ≠ bit p y) : 4*noise ≤ p.fee*(y-x)^2 := by
  cases a : bit p x <;> cases b : bit p y
  · exact False.elim (change (a.trans b.symm))
  · have h := ordered_cut a b hx hy
    exact (Meter.midpoint (h.1.trans h.2.1) p.nonneg).mp ⟨p.mark,h⟩
  · have h := ordered_cut b a hy hx
    rw [sub_sq_comm]
    exact (Meter.midpoint (h.1.trans h.2.1) p.nonneg).mp ⟨p.mark,h⟩
  · exact False.elim (change (a.trans b.symm))

/-- No sequence of certified yes/no tests can put two inputs in
    different leaves without buying the first test that separates them.
    This is not an assertion about pooling unthresholded analog samples. -/
theorem first_split (t : Tree α) {x y : ℝ} (hx : ok t x) (hy : ok t y)
    (h : trail t x ≠ trail t y) : 4*noise ≤ fees t x*(y-x)^2 := by
  induction t with
  | leaf => exact False.elim (h rfl)
  | ask p l r L R =>
    rw [ok] at hx hy
    rw [fees]
    by_cases b : bit p x = bit p y
    · simp only [next,b,trail,ne_eq,List.cons.injEq,true_and] at hx hy h ⊢
      by_cases useR : bit p y = true <;> simp [useR] at hx hy h ⊢
      · exact (R hx.2 hy.2 h).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left p.nonneg) (sq_nonneg _))
      · exact (L hx.2 hy.2 h).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left p.nonneg) (sq_nonneg _))
    · have g : 0 ≤ next p x (fees l x) (fees r x) := by
        unfold next;split <;> exact nonneg _ _
      exact (bit_cost hx.1 hy.1 b).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right g) (sq_nonneg _))

theorem distinct_cost (t : Tree α) {x y : ℝ} (hx : ok t x) (hy : ok t y)
    (h : eval t x ≠ eval t y) : 4*noise ≤ fees t x*(y-x)^2 :=
  first_split t hx hy (fun k => h (same_trail t k).1)

end ProbeTree
