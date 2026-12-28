import Edition
namespace Columns

def anchored (N k : Nat) (f : Line) :=
  ∀ i, f i = true → k ≤ i ∧ i+k ≤ N
def density (k q : Nat) (f : Line) :=
  ∀ a, marks f a k ≤ q
def assemble (N k q : Nat) (f : Line) :=
  ∃ p, valid N k q p ∧ ∀ i, combine p q i = f i

/-- Give the next change to the next paper in cyclic order. -/
def cycle (q : Nat) (f : Line) : Press := fun j i =>
  f i && decide (marks f 0 i % q = j)

theorem before_after {f : Line} {i j : Nat} (ij : i < j) (w : f i = true) :
    marks f 0 i < marks f 0 j := by
  have h := cat f 0 (i+1) (j-(i+1))
  rw [Nat.add_sub_of_le ij,show marks f 0 (i+1) = marks f 0 i + 1 by simp [marks,w]] at h
  simp at h
  omega

theorem cycle_ok {N k q : Nat} {f : Line} (h : anchored N k f) (b : density k q f) :
    valid N k q (cycle q f) := by
  intro c _
  constructor
  · intro i e
    simp only [cycle,Bool.and_eq_true] at e
    exact h i e.1
  · intro i j l x y
    simp only [cycle,Bool.and_eq_true,decide_eq_true_eq] at x y
    have gap := spaced (before_after l x.1) (x.2.trans y.2.symm)
    apply Nat.le_of_not_gt
    intro bad
    have past := before_after bad y.1
    rw [cat,Nat.zero_add] at past
    have := b i
    omega

theorem density_iff {N k q : Nat} {f : Line} (pos : 0 < k) :
    assemble N k q f ↔ anchored N k f ∧ density k q f := by
  constructor
  · rintro ⟨p,h,e⟩
    have same := funext e
    subst f
    exact ⟨frame h,fun a => Nat.le_trans (block h a k (Nat.le_refl _)) (Nat.min_le_right _ _)⟩
  · rintro ⟨h,b⟩
    refine ⟨cycle q f,cycle_ok h b,?_⟩
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [appeared]
    constructor
    · rintro ⟨j,_,t⟩
      exact (Bool.and_eq_true _ _ |>.mp t).1
    · intro hit
      have pq : 0 < q := by
        have u := before_after (show i < i+k by omega) hit
        rw [cat,Nat.zero_add] at u
        have := b i
        omega
      exact ⟨_,Nat.mod_lt (marks f 0 i) pq,by simp [cycle,hit]⟩
end Columns
