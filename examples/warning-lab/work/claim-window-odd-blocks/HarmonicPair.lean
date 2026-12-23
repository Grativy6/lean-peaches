import BlockRing

noncomputable section
namespace Window.Block
open Finset
open scoped Classical

-- A total stand-in for the quotient x / d in R. The only evaluation
-- rule requires d to divide x. We will use positive natural denominators.
def part (x : R) (d : ℕ) : R :=
  if h : (d:R) ∣ x then Classical.choose h else 0

theorem part_mul {x : R} {d : ℕ} (h : (d:R) ∣ x) :
    (d:R) * part x d = x := by
  rw [part,dite_eq_left h]
  exact (Classical.choose_spec h).symm

def O (j : ℕ) : R := 2*(j:R)+1
def reciprocal (j : ℕ) := part 1 (2*j+1)

theorem odd_inv (j : ℕ) : O j * reciprocal j = 1 := by
  have e := part_mul (x:=1) (d:=2*j+1) (unit_cast ⟨j,rfl⟩).dvd
  push_cast at e
  exact e

theorem O_one (j : ℕ) : One (O j) := by
  exact ⟨j,by rw [O,add_sub_cancel_right]⟩

theorem reciprocal_one (j : ℕ) : One (reciprocal j) :=
  (O_one _).inverse (odd_inv _)

theorem inverse_sub {x y z w : R} (h : x*z=1) (g : y*w=1) :
    z-w = (y-x)*(z*w) := by
  linear_combination w*h-z*g

theorem reciprocal_diff (a b : ℕ) : 2*((a:R)-b) ∣ reciprocal a - reciprocal b := by
  rw [inverse_sub (odd_inv a) (odd_inv b)]
  exact ⟨-(reciprocal a*reciprocal b),by unfold O;ring⟩

def left (t a j : ℕ) := 2^(t+1)*a+j
def right (t a j : ℕ) := 2^(t+1)*a+(2^(t+1)-1-j)
def pair (t a j : ℕ) := reciprocal (left t a j) * reciprocal (right t a j)

theorem pair_one (t a j : ℕ) : One (pair t a j) :=
  (reciprocal_one _).mul (reciprocal_one _)

theorem across (t a b j : ℕ) :
    2^(t+2)*((a:R)-b) ∣ pair t a j-pair t b j := by
  have move (c : ℕ) : 2^(t+2)*((a:R)-b) ∣
      reciprocal (2^(t+1)*a+c)-reciprocal (2^(t+1)*b+c) := by
    have d := reciprocal_diff (2^(t+1)*a+c) (2^(t+1)*b+c)
    push_cast at d
    rwa [show 2*((2:R)^(t+1)*a+c-(2^(t+1)*b+c))=2^(t+2)*(a-b) by ring] at d
  unfold pair
  rw [show ∀ w x y z : R, w*x-y*z=(w-y)*x+y*(x-z) from fun _ _ _ _ => by ring]
  exact dvd_add (dvd_mul_of_dvd_left (move j) _) (dvd_mul_of_dvd_right (move _) _)

theorem pair_sum (t a j : ℕ) (lt : j < 2^t) :
    O (left t a j) + O (right t a j) = 2^(t+2)*O a := by
  have h : left t a j + right t a j+1 = 2^(t+1)*(2*a+1) := by
    unfold left right
    rw [Nat.mul_add _ (2*a) 1,Nat.mul_one,←Nat.mul_assoc,Nat.mul_right_comm]
    have h' := Nat.pow_le_pow_right (by decide : 0<2) (show t≤t+1 by omega)
    omega
  have e := congrArg (fun n : ℕ => (n:R)) h
  push_cast at e
  unfold O
  rw [pow_succ (2:R) (t+1)]
  linear_combination 2*e

theorem within (t a i j : ℕ) (hi : i < 2^t) (hj : j < 2^t) :
    4*((i:R)-j) ∣ pair t a i-pair t a j := by
  have inv (r : ℕ) : (O (left t a r)*O (right t a r))*pair t a r = 1 := by
    rw [pair,mul_mul_mul_comm,odd_inv,odd_inv,mul_one]
  rw [inverse_sub (inv i) (inv j)]
  apply dvd_mul_of_dvd_left
  have dl : O (left t a j)-O (left t a i) = 2*((j:R)-i) := by
    unfold O left
    push_cast
    ring
  have eq : O (left t a j)*O (right t a j)-O (left t a i)*O (right t a i) =
      2*((j:R)-i)*(O (right t a j)-O (left t a i)) := by
    rw [←dl]
    linear_combination O (left t a i) * (pair_sum t a j hj - pair_sum t a i hi)
  rw [eq]
  refine ⟨(left t a i:R)-(right t a j:R),?_⟩
  unfold O
  ring

end Window.Block
