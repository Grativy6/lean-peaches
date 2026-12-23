import FixedCubic

namespace Stripes.Fixed
open Cubic

variable {i b : ℕ} {Z S W : ℤ}

theorem first_column (Z S W : ℤ) (j : ℕ) :
    (make Z S W j).1.const=0 ∧ (make Z S W j).1.a=0 ∧
    (make Z S W j).1.linear=Z*j.factorial := by
  induction j with
  | zero => simp [make]
  | succ j ih =>
    simp only [make,times,ih.1,ih.2.1,ih.2.2,Nat.factorial_succ]
    push_cast
    refine ⟨by ring,by ring,by ring⟩

theorem second_column (Z S W : ℤ) (r : ℕ) :
    (make Z S W (r+2)).2.const=0 ∧
    (make Z S W (r+2)).2.a=2^(r+2)*r.factorial*W ∧
    (make Z S W (r+2)).2.linear=
      ((2:ℤ)^(r+2)*S-(r+3:ℤ)*Z)*r.factorial := by
  induction r with
  | zero => norm_num [make,times,Cubic.plus];constructor <;> ring
  | succ j ih =>
    obtain ⟨zero,a,linear⟩ := first_column Z S W (j+2)
    rw [show j.succ+2=j+2+1 from rfl,make]
    simp only [times,Cubic.plus,zero,a,linear,ih.1,ih.2.1,ih.2.2]
    rw [show (j+2).factorial=(j+2)*(j+1)*j.factorial by
      rw [Nat.factorial_succ,Nat.factorial_succ];ring,Nat.factorial_succ,pow_succ _ (j+2)]
    push_cast
    exact ⟨by ring,by ring,by ring⟩

theorem first_layer (side : b ≤ 1) (index : 2 ≤ i) (positive : 0 < W) :
    let p := coefficients b i (2^i) (1+b*i) W
    p.const=0 ∧ p.linear=0 ∧ 0<p.a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' index
  obtain ⟨zero,a,linear⟩ := first_column ((2:ℤ)^(r+2)) ((1:ℤ)+b*↑(r+2:ℕ)) W (r+2)
  obtain ⟨u,v,w⟩ := second_column ((2:ℤ)^(r+2)) ((1:ℤ)+b*↑(r+2:ℕ)) W r
  have fact : 0 < (r.factorial:ℤ) := by exact_mod_cast Nat.factorial_pos _
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · dsimp only [coefficients]
    rw [ite_eq_left rfl]
    simp only [Cubic.plus,times,zero,a,linear,u,v,w,Nat.factorial_succ]
    push_cast
    refine ⟨by ring,by ring,?_⟩
    have big : (0:ℤ)<r+2-1 := by omega
    have power : (0:ℤ)<2^(r+2) := by positivity
    simpa using mul_pos big (mul_pos (mul_pos power fact) positive)
  dsimp only [coefficients]
  rw [ite_eq_right (by decide : (1:ℕ)≠0)]
  rw [u,v,w]
  push_cast
  exact ⟨trivial,by ring,by positivity⟩

end Stripes.Fixed
