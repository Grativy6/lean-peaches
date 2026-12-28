import Reach

namespace Short

/-- A step of 2^r adds an odd multiple of 2^q. Two more bits fit
    inside the squared step, so the next step can double safely. -/
def Seed (f : ℕ → ℤ) (x r q : ℕ) :=
  q+2 ≤ r+r ∧ (2:ℤ)^q ∣ f x ∧
    (2:ℤ)^(q+1) ∣ f (x+2^r) - f x - 2^q

theorem tangent {d x r q : ℕ} {a b f}
    (P : shape (d+2) a b f) (H : q+2 ≤ r+r) (j : ℕ) :
    ∃ u : ℤ, f (x+2^r*j) = f x + j*(f (x+2^r)-f x) + (2:ℤ)^(q+2)*u := by
  obtain ⟨g,G,A⟩ := P.2 x
  obtain ⟨h,_,B⟩ := G.2 (x+2^r)
  obtain ⟨t,T⟩ := pow_dvd_pow (2:ℤ) H
  refine ⟨t*j*(j-1)*h (x+2^r*j),?_⟩
  have e := A (x+2^r*j)
  have z := A (x+2^r)
  have v := B (x+2^r*j)
  push_cast at e z v
  rw [pow_add] at T
  linear_combination e - j * z + (2:ℤ)^r * j * v +
    j * ((j:ℤ)-1) * h (x+2^r*j) * T

theorem grow {d x r q : ℕ} {a b f}
    (P : shape (d+2) a b f) (H : Seed f x r q) :
    ∃ y, x<y ∧ x ≡ y [MOD 2^r] ∧ Seed f y (r+1) (q+1) := by
  obtain ⟨room,⟨c,C⟩,⟨v,V⟩⟩ := H
  let j := if c%2=0 then 2 else 1
  have E : ∃ i : ℤ, c + j = 2*i := by
    refine ⟨c/2+1,?_⟩
    unfold j;split <;> omega
  have p : 0 < j := by unfold j;split <;> decide
  obtain ⟨i,I⟩ := E
  obtain ⟨u,U⟩ := tangent (x:=x) P room j
  obtain ⟨w,W⟩ := tangent (x:=x) P room (j+2)
  rw [pow_succ] at V
  refine ⟨x+2^r*j,Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos r) p),
    (Nat.add_mul_mod_self_left x (2^r) j).symm,by omega,?_,?_⟩
  · refine ⟨i+j*v+2*u,?_⟩
    rw [pow_succ]
    rw [pow_succ,pow_succ] at U
    linear_combination U + C + j * V + (2:ℤ)^q * I
  · refine ⟨v+w-u,?_⟩
    rw [show x+2^r*j+2^(r+1)=x+2^r*(j+2) by ring]
    push_cast at W
    rw [pow_succ,pow_succ] at U W ⊢
    linear_combination W - U + 2 * V

theorem climb {d x r q : ℕ} {a b f}
    (P : shape (d+2) a b f) (H : Seed f x r q) (i : ℕ) :
    ∃ y, x+i ≤ y ∧ x ≡ y [MOD 2^r] ∧ Seed f y (r+i) (q+i) := by
  induction i with
  | zero => exact ⟨x,le_rfl,Nat.ModEq.refl _,H⟩
  | succ i ih =>
    obtain ⟨y,Y,E,S⟩ := ih
    obtain ⟨z,Z,F,T⟩ := grow P S
    exact ⟨z,by omega,E.trans (F.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_add_right _ _))),T⟩

end Short
