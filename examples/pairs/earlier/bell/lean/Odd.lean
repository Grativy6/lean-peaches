import Fold
namespace Gaps
open Bell Covers

def neighbors (n : Nat) (p : Mask) (i j : Nat) :=
  inPlay n p i ∧ inPlay n p j ∧ i<j ∧ ∀ x, inPlay n p x → i<x → j≤x
def ends (n : Nat) (p : Mask) (i j : Nat) :=
  inPlay n p i ∧ inPlay n p j ∧ ∀ x, inPlay n p x → i≤x ∧ x≤j
variable {n l b r i j : Nat} {p : Mask} {a f : MapN}

theorem mono (h : Runs n p l b a f) (x : inPlay n p i) (y : inPlay n p j) (lt : i≤j) :
    f i ≤ f j := by
  have z := (h.2 _ x).1
  have h1 := (h.2 _ x).2.2 _ z
  have h2 := (h.2 _ y).2.2 _ z
  omega

theorem step_count (h : Runs n p l b a f) (pr : neighbors n p i j) :
    f j = f i + (j-i)%2 := by
  obtain ⟨x,y,lt,next⟩ := pr
  have lo := mono h x y (Nat.le_of_lt lt)
  have hi : f j ≤ f i+1 := by
    apply Nat.le_of_not_gt
    intro bad
    have z : f i+1<l := Nat.lt_trans bad (h.2 _ y).1
    obtain ⟨w,u⟩ := h.1 _ z
    have g := (h.2 _ x).2.2 _ z
    have := mono h y w (next _ w (by omega))
    omega
  have := (h.2 _ x).2.1
  have := (h.2 _ y).2.1
  omega

theorem closing (oddN : n%2=1) (h : Runs n p l b a f) (e : ends n p i j) :
    f i=0 ∧ turns l = f j + (n+i-j)%2 := by
  obtain ⟨x,y,c⟩ := e
  have start : f i=0 := by
    obtain ⟨w,d⟩ := h.1 0 (by have := (h.2 _ x).1;omega)
    have := mono h x w (c _ w).1
    omega
  have t := (h.2 _ y).1
  obtain ⟨w,d⟩ := h.1 (l-1) (by omega)
  have := mono h w y (c _ w).2
  have := y.1
  have := (h.2 _ x).2.1
  have := (h.2 _ y).2.1
  unfold turns
  split <;> omega

theorem empty (none : ¬∃ i, inPlay n p i) (q : Nat) :
    adaptive n (live n p) q ∧ fixed n (live n p) q := by
  have impossible (u : Card) (h : live n p u) : False := none ⟨_,location h⟩
  exact ⟨⟨.leaf,Nat.zero_le _,fun u _ h => (impossible u h).elim⟩,
         ⟨[],Nat.zero_le _,fun u _ h => (impossible u h).elim⟩⟩

theorem all_costs (h : Size n p r) (q : Nat) :
    (adaptive n (live n p) q ↔ 2*r ≤ 2^q) ∧ (fixed n (live n p) q ↔ r ≤ q) := by
  by_cases e : ∃ i, inPlay n p i
  · exact costs h e q
  · obtain ⟨l,b,a,f,g,rfl⟩ := h
    have z : l=0 := Nat.eq_zero_of_not_pos fun v => e ⟨a 0,(g.1 _ v).1⟩
    obtain ⟨a1,b1⟩ := empty e q
    subst l
    exact ⟨iff_of_true a1 (Nat.zero_le _),iff_of_true b1 (Nat.zero_le _)⟩

theorem only_size (s : Nat) (x : Size n p r) (y : Size n p s) : r=s :=
  Nat.le_antisymm ((all_costs x s).2.mp ((all_costs y s).2.mpr (Nat.le_refl _)))
    ((all_costs y r).2.mp ((all_costs x r).2.mpr (Nat.le_refl _)))

theorem one_book (s : Nat) (u : ∃ i, inPlay n p i) :
    Private n s (inPlay n p) ↔ ¬adaptive n (live n p) 1 := by
  obtain ⟨i,e⟩ := u
  obtain ⟨l,b,a,f,h⟩ := scan n p
  have size : Size n p (turns l) := ⟨l,b,a,f,h,rfl⟩
  rw [privacy size (Nat.lt_of_le_of_lt (Nat.zero_le _) e.1), (all_costs size 1).1]
  have o := odd (show 0<l by have := (h.2 _ e).1;omega)
  omega
end Gaps
