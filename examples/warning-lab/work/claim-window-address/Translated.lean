import Coordinates

namespace Window.Address
open Window.Scale Window.EvenRoot Window.Turn Finset

def translated (m a b j : ℕ) : ℤ :=
  ∑ i∈range (m+1), coeffRoot m i * (2^(a+1))^j *
    (shift (2*m) b)^(m-i-j) * (m-i).choose j

theorem pad (x y : ℤ) {j m : ℕ} (le : j≤m) :
    (x+y)^j = ∑ i∈range (m+1), x^i*y^(j-i)*j.choose i := by
  rw [add_pow]
  apply sum_subset (range_mono (by omega))
  intro i _ short
  have e : j < i := by rw [mem_range] at short;omega
  rw [Nat.choose_eq_zero_of_lt e,Nat.cast_zero,mul_zero]

theorem row_eq (m a b n : ℕ) :
    row m (branch a b n) =
    ∑ j∈range (m+1), translated m a b j*(n:ℤ)^j := by
  have e : shift (2*m) (branch a b n)=2^(a+1)*(n:ℤ)+shift (2*m) b := by
    unfold shift branch
    push_cast
    ring
  rw [row,H,e,form]
  simp only [translated,sum_mul]
  rw [sum_comm (s:=range (m+1)) (t:=range (m+1))]
  apply sum_congr rfl
  intro i _
  rw [pad _ _ (Nat.sub_le m i),mul_sum]
  apply sum_congr rfl
  intro j _
  ring

def Tested (m a t b : ℕ) :=
  (2:ℤ)^(t+2) ∣ translated m a b 1 - 2^(t+1) ∧
  ∀ j<m+1, 2≤j → (2:ℤ)^(t+2) ∣ translated m a b j

def test (m a t b : ℕ) :=
  decide ((2:ℤ)^(t+2) ∣ translated m a b 1-2^(t+1)) &&
  (List.range (m+1)).all (fun j => decide (2≤j → (2:ℤ)^(t+2) ∣ translated m a b j))

theorem test_iff (m a t b : ℕ) : test m a t b=true ↔ Tested m a t b := by
  simp only [test,Tested,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]

theorem difference {m a t b : ℕ} (p : 0<m) (h : Tested m a t b) (i j : ℕ) :
    ∃ z : ℤ, Odd z ∧ row m (branch a b i)-row m (branch a b j) =
    2^(t+1)*((i:ℤ)-j)*z := by
  let keep := (range (m+1)).erase 1
  let term := fun r => translated m a b r*((i:ℤ)^r-(j:ℤ)^r)
  have v : (2:ℤ)^(t+2)*((i:ℤ)-j) ∣ ∑ r∈keep, term r := by
    apply Finset.dvd_sum
    intro r hr
    obtain ⟨ne,lt⟩ := mem_erase.mp hr
    by_cases z : r=0
    · simp [term,z]
    exact mul_dvd_mul (h.2 r (mem_range.mp lt) (by omega)) (sub_dvd_pow_sub_pow _ _ _)
  have e : row m (branch a b i)-row m (branch a b j)=
      (∑ r∈keep, term r)+translated m a b 1*((i:ℤ)-j) := by
    have step := sum_erase_add (range (m+1)) term (mem_range.mpr (by omega : 1<m+1))
    have u : translated m a b 1*((i:ℤ)-j)=term 1 := by simp [term]
    rw [row_eq,row_eq,←sum_sub_distrib,u]
    unfold keep
    rw [step]
    exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  obtain ⟨x,hx⟩ := v
  obtain ⟨y,hy⟩ := h.1
  refine ⟨2*(x+y)+1,⟨_,rfl⟩,?_⟩
  rw [e,hx,pow_succ _ (t+1)]
  rw [pow_succ _ (t+1)] at hy
  linear_combination ((i:ℤ)-j)*hy

theorem from_test {m a t : ℕ} (p : 0<m) (u : Uniform m t)
    (ok : (List.range (2^a)).all (test m a t)=true) : Resolves m a t := by
  intro b lo i j L
  have h := (Window.Address.test_iff _ _ _ _).mp
    (List.all_eq_true.mp ok b (List.mem_range.mpr lo))
  obtain ⟨z,o,e⟩ := difference p h i j
  exact compare u (by decide : Odd (1:ℤ)) o (by simpa using e) L

end Window.Address
