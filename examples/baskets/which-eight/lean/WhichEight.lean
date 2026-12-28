import Spare
import Outside
noncomputable section
namespace WhichEight
open ClockAlgebra ClockRank Crossings OneDigit Spare Outside
set_option maxHeartbeats 3000000



def Times (m : Nat) (x : Nat → K) :=
  (∀ i, i<m → 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ i j, i<j → j<m → x i<x j)

def Determines (m n : Nat) (x y : Nat → K) :=
  ∀ p q d : Q, Legal d →
    (∀ i, i<m → ratio p d (x i)=ratio numX base (x i)) →
    (∀ i, i<n → ratio q d (y i)=ratio numY base (y i)) →
    ∀ t : K, 0 ≤ t → t ≤ 1 → ratio p d t=ratio numX base t ∧ ratio q d t=ratio numY base t

theorem equality_law (p u d : Q) (h : Legal d) (t : K) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ratio p d t=ratio u base t ↔ cross p u d t=0 := by
  unfold ratio cross
  rw [div_eq_div_iff (h _ lo hi).ne' (base_law _ lo hi).ne',sub_eq_zero]

theorem identity_law (p q d : Q) (h : Legal d)
    (same : ∀ t : K, 0 ≤ t → t ≤ 1 → ratio p d t=ratio numX base t ∧ ratio q d t=ratio numY base t) :
    Identical p q d := by
  have x (s : K) (lo : 0 ≤ s) (hi : s ≤ 1) := (equality_law p numX d h s lo hi).mp (same _ lo hi).1
  have y (s : K) (lo : 0 ≤ s) (hi : s ≤ 1) := (equality_law q numY d h s lo hi).mp (same _ lo hi).2
  apply eight_law
  · refine ⟨0,1/4,1/2,3/4,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (apply x <;> norm_num) | norm_num
  · apply triple_law
    refine ⟨0,1/2,1,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (apply y <;> norm_num) | norm_num

theorem translation_law (m n : Nat) (x y : Nat → K) (hx : Times m x) (hy : Times n y) :
    Determines m n x y ↔ Gets m n x y := by
  constructor
  · intro given p q d h gx gy
    exact identity_law _ _ _ h (given _ _ _ h
      (fun i hi => (equality_law _ _ _ h _ (hx.1 i hi).1 (hx.1 i hi).2).mpr (gx i hi))
      (fun i hi => (equality_law _ _ _ h _ (hy.1 i hi).1 (hy.1 i hi).2).mpr (gy i hi)))
  · intro got p q d h gx gy
    exact motion_law _ _ _ h (got _ _ _ h
      (fun i hi => (equality_law _ _ _ h _ (hx.1 i hi).1 (hx.1 i hi).2).mp (gx i hi))
      (fun i hi => (equality_law _ _ _ h _ (hy.1 i hi).1 (hy.1 i hi).2).mp (gy i hi)))

theorem three_law {m : Nat} {x : Nat → K} {f : K → K} (h : Times m x)
    (z : ∀ i, i<m → f (x i)=0) (k : 3 ≤ m) : Triple f :=
  ⟨x 0,x 1,x 2,(h.1 0 (by omega)).1,h.2 0 1 (by decide) (by omega),
    h.2 1 2 (by decide) (by omega),(h.1 2 (by omega)).2,
    z 0 (by omega),z 1 (by omega),z 2 (by omega)⟩

theorem four_law {m : Nat} {x : Nat → K} {f : K → K} (h : Times m x)
    (z : ∀ i, i<m → f (x i)=0) (k : 4 ≤ m) : Four f :=
  ⟨x 0,x 1,x 2,x 3,(h.1 0 (by omega)).1,h.2 0 1 (by decide) (by omega),
    h.2 1 2 (by decide) (by omega),h.2 2 3 (by decide) (by omega),(h.1 3 (by omega)).2,
    z 0 (by omega),z 1 (by omega),z 2 (by omega),z 3 (by omega)⟩

theorem five_law {m : Nat} {x : Nat → K} {f : K → K} (h : Times m x)
    (z : ∀ i, i<m → f (x i)=0) (k : 5 ≤ m) : Five f :=
  ⟨x 0,x 1,x 2,x 3,x 4,h.2 0 1 (by decide) (by omega),h.2 1 2 (by decide) (by omega),
    h.2 2 3 (by decide) (by omega),h.2 3 4 (by decide) (by omega),
    z 0 (by omega),z 1 (by omega),z 2 (by omega),z 3 (by omega),z 4 (by omega)⟩

theorem exact_law (m n : Nat) (x y : Nat → K) (a : Times m x) (b : Times n y) :
    Determines m n x y ↔ 3 ≤ m ∧ 3 ≤ n ∧ 8 ≤ m+n := by
  rw [translation_law _ _ _ _ a b]
  constructor
  · intro got
    exact ⟨(sides_law m n x y got).1,(sides_law m n x y got).2,total_law m n x y got⟩
  · rintro ⟨hm,hn,u⟩ p q d _ hx hy
    have t := three_law a hx hm
    have w := three_law b hy hn
    by_cases g : 5 ≤ m
    · exact eight_law _ _ _ (five_law a hx g) (triple_law _ w)
    by_cases k : 5 ≤ n
    · exact other_law p q d t w (vanishing_law _ _ _ (five_law b hy k))
    exact wall_law p q d t w (four_law a hx (by omega)) (four_law b hy (by omega))
end WhichEight
