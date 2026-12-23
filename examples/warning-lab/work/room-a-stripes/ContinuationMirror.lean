import ShiftedMirror

noncomputable section
namespace Stripes.Continue
open Center Density Moments Run Reflection

variable {k l a d p n N y m : ℕ}

def ChildPair (a d k l : ℕ) : Prop := Paired (a+2^d) (d+2) k l

theorem child_to_parent (t : Transfer k a n p d) (pair : ChildPair a d k l) :
    Paired a d k l := by
  have pos := t.shape.size
  have pow := Nat.two_pow_pos d
  have next := (show Paired (a+2^d) (d+2) k l from pair).reduce (Nat.le_add_right d 2)
  rw [Paired,show a+2^d-1=a-1+2^d by omega,Nat.ModEq,Nat.add_mod_right] at next
  exact next

theorem parent_to_child (t : Transfer k a n p d) (pair : Paired a (d+2) k l) :
    ChildPair a d k (2^d+l) := by
  have step := (show k+l ≡ a-1 [MOD 2^(d+2)] from pair).add_right (2^d)
  have pos := t.shape.size
  have pow := Nat.two_pow_pos d
  rwa [show k+l+2^d=k+(2^d+l) by omega,show a-1+2^d=a+2^d-1 by omega] at step

theorem charges (t : Transfer k a n p d) (pair : ChildPair a d k l)
    (cover : tri (d+1) ≤ N) (short : N < 2^d) :
    High (read l a d N 1-read k a d N 1) ((baseOrder d p:ℤ)+4) ∧
    Exact (read l a d N 3-read k a d N 3) ((baseOrder d p:ℤ)+3) := by
  obtain ⟨x,big,aux⟩ := representatives a k (precision a (Run.cost k a) d)
  have late := t.terms.2.1
  have deep : d+2 ≤ precision a (Run.cost k a) d := by unfold precision;omega
  have near := parent_to_child t (aux.reduce deep)
  have inWord := (show Paired (a+2^d) (d+2) k (2^d+x) from near).partner pair
  have copy := t.reflect (child_to_parent t near)
  have same : (2^d+x)%2^d=l%2^d := Nat.ModEq.of_dvd (pow_dvd_pow 2 (Nat.le_add_right d 2))
    (show 2^d+x ≡ l [MOD 2^(d+2)] from inWord)
  have keep (y : ℕ) (odd : Odd y) :
      High (read l a d N y-read (2^d+x) a d N y) ((baseOrder d p:ℤ)+4) := by
    have := (copy.same_bits (fits t cover) short odd same 2).mpr inWord
    exact this.of_le (by omega)
  have left := precise_move t aux big cover short (by decide : Odd 1)
  rw [Nat.cast_one,sub_self,zero_mul,mul_zero,sub_zero] at left
  have leftEq := (keep 1 (by decide)).add left
  rw [sub_add_sub_cancel] at leftEq
  have right := precise_move t aux big cover short (by decide : Odd 3)
  have slope := (sign t.shape aux (by omega)).1
  have two : Exact (1-((3:ℕ):ℚ)) 1 := by
    norm_num
    simpa using of_order (OrderTwo.pow 1).neg
  have change := (multiplier_price t 3).mul (two.mul slope)
  have first := change.add (right.of_le (by omega))
  rw [add_comm,sub_add_cancel] at first
  have both := first.add ((keep 3 (by decide)).of_le (by omega))
  rw [add_comm,sub_add_sub_cancel] at both
  exact ⟨leftEq,by convert both using 1;omega⟩

theorem child_digits (t : Transfer k a n p d) (pair : ChildPair a d k l)
    (cover : tri (d+1) ≤ N) (short : N < 2^d) :
    (checkAt l a d N p 0 1 ↔ checkAt k a d N p 0 1) ∧
    (checkAt l a d N p 1 1 ↔ checkAt k a d N p 1 1) ∧
    (checkAt l a d N p 0 2 ↔ checkAt k a d N p 0 2) ∧
    (checkAt k a d N p 1 1 → (checkAt l a d N p 1 2 ↔ ¬checkAt k a d N p 1 2)) := by
  obtain ⟨left,right⟩ := charges t pair cover short
  unfold checkAt
  rw [show 1+2*0=1 by rfl,show 1+2*1=3 by rfl,
    show ((baseOrder d p+2+1:ℕ):ℤ)=(baseOrder d p:ℤ)+3 by omega,
    show ((baseOrder d p+2+2:ℕ):ℤ)=(baseOrder d p:ℤ)+4 by omega]
  refine ⟨replace_high (left.of_le (by omega)),replace_high right.high,replace_high left,?_⟩
  intro first
  constructor
  · intro here there
    have := right.le (here.sub there)
    omega
  intro bad
  have prev := visible first (by rwa [show (baseOrder d p:ℤ)+3+1=baseOrder d p+4 by omega])
  have next := cancel_equal right prev
  rw [sub_add_cancel] at next
  exact next.of_le (by omega)

end Stripes.Continue
