import Rule

/-! Two degrees of repetition. A shape records the numbers needed to
assemble a multiset. The extra address itself is carried separately. -/
namespace Mixed
open ExactCut

structure Shape (m i j k l h : ℕ) (xs : List ℕ) : Prop where
  size : xs.length = 4*(i+j+k+2*(l+h))
  leftQ : xs.count m = i+j+k+2*(l+h)
  rightQ : xs.count (3*m+1) = i+j+k+2*(l+h)
  one : xs.count 1 = i+j+(l+h)
  far : xs.count (4*m) = i+k+(l+h)
  before : xs.count (2*m) = k+l
  after : xs.count (2*m+1) = j+h
  lo : charge (low m) xs = l
  hi : charge (high m) xs = h

variable {m i j k l h g : ℕ} {xs ys : List ℕ}

theorem Shape.rule (a : Shape m i j k l h xs) :
    Rule m (i+j+k+2*(l+h)) xs := by
  rcases a with ⟨a,b,c,d,e,f,u,v,w⟩
  constructor <;> omega

theorem Rule.weights (a : Rule m g xs) :
    ∃ i j k, i+j+k+2*(charge (low m) xs + charge (high m) xs) = g ∧
      Shape m i j k (charge (low m) xs) (charge (high m) xs) xs := by
  obtain ⟨len,u,v,f,b,l,h,ab⟩ := a
  refine ⟨xs.count 1 + xs.count (4*m) - g, xs.count (2*m+1) - charge (high m) xs,
    xs.count (2*m) - charge (low m) xs,by omega,?_⟩
  constructor <;> omega

theorem add_count (p : ℕ → Prop) (xs ys : List ℕ) :
    charge p (xs ++ ys) = charge p xs + charge p ys := by
  classical
  induction xs with
  | nil => simp [charge]
  | cons a xs ih => rw [List.cons_append,charge,ih,charge];omega

theorem Shape.plus {i' j' k' l' h' : ℕ} (a : Shape m i j k l h xs)
    (b : Shape m i' j' k' l' h' ys) :
    Shape m (i+i') (j+j') (k+k') (l+l') (h+h') (xs++ys) := by
  rcases a with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩
  rcases b with ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  constructor <;> first | (rw [List.length_append]; omega) |
    (rw [List.count_append];omega) | (rw [add_count];omega)

theorem perm_count {p : ℕ → Prop} (same : xs.Perm ys) : charge p xs = charge p ys := by
  classical
  induction same with
  | nil => rfl
  | cons a h ih => rw [charge,charge,ih]
  | swap a b l => simp only [charge];omega
  | trans a b h g => exact h.trans g

theorem Shape.perm (a : Shape m i j k l h xs) (eq : xs.Perm ys) :
    Shape m i j k l h ys := by
  rcases a with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩
  constructor <;> first | (rwa [←eq.length_eq]) | (rwa [←eq.count_eq]) |
    (rwa [←perm_count eq])

theorem Shape.unique {i' j' k' l' h' : ℕ} (a : Shape m i j k l h xs)
    (b : Shape m i' j' k' l' h' ys) (eq : xs.Perm ys) :
    i = i' ∧ j = j' ∧ k = k' ∧ l = l' ∧ h = h' := by
  rcases a.perm eq with ⟨_,_,_,u,_,v,w,p,q⟩
  rcases b with ⟨_,_,_,u',_,v',w',p',q'⟩
  omega

theorem Shape.overlap (a : Shape m i j k l h xs) (b : Shape m i j k l h ys)
    (x : ℕ) (slot : x = m ∨ x = 3*m+1 ∨ x = 1 ∨ x = 4*m ∨ x = 2*m ∨ x = 2*m+1) :
    xs.count x = ys.count x := by
  rcases slot with z|z|z|z|z|z <;> subst x
  · exact a.leftQ.trans b.leftQ.symm
  · exact a.rightQ.trans b.rightQ.symm
  · exact a.one.trans b.one.symm
  · exact a.far.trans b.far.symm
  · exact a.before.trans b.before.symm
  exact a.after.trans b.after.symm

theorem nil_shape (m : ℕ) : Shape m 0 0 0 0 0 [] := by constructor <;> rfl
end Mixed
