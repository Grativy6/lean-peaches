import QuarterWave
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {t x y : ℕ}

def toll (t : ℕ) := if t=1 then 2 else 0
def mark (t x y : ℕ) := x+y+toll t

theorem toll_cast (t : ℕ) : (toll t:R)=phase t := by
  simp [phase,toll]

theorem mark_cases (t : ℕ) (ox : Odd x) (oy : Odd y) :
    mark t x y % 4 = 0 ∨ mark t x y % 4 = 2 := by
  have h := Nat.even_iff.mp (even_pair ox oy)
  unfold mark toll;split <;> omega

theorem quarter_shape (p : 1≤t) (ox : Odd x) (oy : Odd y) :
    ∃ c : R, level (t+2) (2^t) x-level (t+2) (2^t) y =
      2^(2*t)*((x:R)-y)*(4*c-mark t x y) := by
  obtain ⟨a,⟨b,B⟩,A⟩ := first_piece (by omega : 2≤t+2) (even_pair ox oy)
  rw [show 2*(t+2)-3=2*t+1 by omega,pow_succ,eq_add_of_sub_eq B] at A
  obtain ⟨d,D⟩ := quarter_piece p 2 le_rfl (by decide) ox oy
  have e (j : ℕ) : level (t+2) (2^t) j=level (t+2) 0 j+piece (t+2) t 2 j := by
    simpa using add_block (u:=t+2) (t:=t) (j:=2) (w:=1) j
      (by rw [show t+2-1=t+1 by omega,Nat.pow_succ])
  refine ⟨1+b+d,?_⟩
  rw [e,e y,mark,Nat.cast_add,Nat.cast_add,toll_cast]
  linear_combination A + D

theorem quarter_one (p : 1≤t) (ox : Odd x) (oy : Odd y)
    (yes : mark t x y%4=2) : Reacts (t+2) (2^t) x y (2*t+1) := by
  obtain ⟨c,C⟩ := quarter_shape p ox oy
  have f : mark t x y=2+4*(mark t x y/4) := by omega
  let w : R := c-↑(mark t x y/4)
  refine ⟨2*w-1,⟨w-1,by ring⟩,?_⟩
  rw [C,f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,pow_succ]
  unfold w
  ring

theorem quarter_more (p : 1≤t) (ox : Odd x) (oy : Odd y)
    (no : mark t x y%4=0) : (2:R)^(2*t+2)*((x:R)-y)∣
        level (t+2) (2^t) x-level (t+2) (2^t) y := by
  obtain ⟨c,C⟩ := quarter_shape p ox oy
  obtain ⟨v,V⟩ := Nat.dvd_of_mod_eq_zero no
  refine ⟨c-v,?_⟩
  rw [C,V,Nat.cast_mul,Nat.cast_ofNat,pow_add];ring

theorem half_step (p : 1≤t) (ox : Odd x) (oy : Odd y) :
    Reacts (t+2) (2^(t+1)) x y (2*t+1) := by
  obtain ⟨d,D⟩ := quarter_shape p ox oy
  obtain ⟨c,C⟩ := quarter_piece p 3 (by decide) (by decide) ox oy
  have e (j : ℕ) :
      level (t+2) (2^(t+1)) j=level (t+2) (2^t) j+piece (t+2) t 3 j := by
    have z := add_block (u:=t+2) (t:=t) (j:=2) (w:=2) j
      (by rw [show t+2-1=t+1 by omega,Nat.pow_succ])
    have s := add_block (u:=t+2) (t:=t) (j:=2) (w:=1) j
      (by rw [show t+2-1=t+1 by omega,Nat.pow_succ])
    rw [Nat.pow_succ,z,sum_range_succ _ 1,←add_assoc,←s,mul_one]
  have v : (2:R) ∣ (mark t x y:R) := by
    have h := mark_cases t ox oy
    have m : 2^1 ∣ mark t x y := by omega
    exact (cast_dvd 1 _).mpr m
  obtain ⟨a,A⟩ := v
  refine ⟨1-(mark t x y:R)+2*(c+d),⟨c+d-a,by linear_combination -A⟩,?_⟩
  rw [e,e y,pow_succ]
  rw [mark,Nat.cast_add,Nat.cast_add,toll_cast] at D ⊢
  linear_combination D+C

theorem quarter_at_four (lo : 2≤t) (ox : Odd x) (oy : Odd y) :
    mark t x y%4=2 ↔ x%4=y%4 := by
  have := Nat.odd_iff.mp ox;have := Nat.odd_iff.mp oy
  rw [mark,toll,ite_eq_right (by omega : t≠1)]
  omega

theorem quarter_at_three (ox : Odd x) (oy : Odd y) :
    mark 1 x y%4=2 ↔ x%4≠y%4 := by
  have := Nat.odd_iff.mp ox;have := Nat.odd_iff.mp oy
  rw [mark,toll,ite_eq_left rfl];omega

end Window.High
