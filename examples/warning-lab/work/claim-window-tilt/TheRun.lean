import LastDigitsHere

namespace Window.Turn
open Window.K Window.Warning

theorem odd_tail {n : ℕ} (h : Later n) :
    ∃ i : ℕ, value (shift 16 n) eighth=(2:ℤ)^14*(2*i+1) := by
  have large := (beyond h.1 h.2).2
  have p : 0<shift 16 n := by unfold bigStart at large;unfold shift;omega
  have pos : 0<value (shift 16 n) eighth := by
    simp only [eighth,value]
    positivity
  obtain ⟨a,eq⟩ := odd_eighth (n-7)
  rw [← show shift 16 n=2*((n-7:ℕ):ℤ)+1 by unfold bigStart at large;unfold shift;omega] at eq
  have non : 0≤7*a+3 := by omega
  refine ⟨(7*a+3).toNat,?_⟩
  rw [Int.toNat_of_nonneg non,eq]
  ring

-- Read the two quarter bits separately from the preceding run.
theorem quarters {n b : ℕ} (h : Later n) (e : ways n 16=2^b) :
    let z := root b (length n+2)
    (z%4=1 ∨ z%4=2) ∧ ∃ i : ℕ, z/4+1=2^(length n+14)*(2*i+1) := by
  obtain ⟨i,eq⟩ := odd_tail h
  have v := last_two h e
  dsimp only at v ⊢
  rw [eq,←mul_assoc,←pow_add,
    show length n+2+14=length n+14+2 by omega,pow_add _ _ 2] at v
  have step : (2:ℤ)^(length n+14)*2^2*(2*i+1)=
      4*((2^(length n+14)*(2*i+1):ℕ):ℤ) := by push_cast;ring
  rw [step] at v
  exact ⟨by omega,i,by omega⟩

theorem next_zero {x r i : ℕ} (h : x+1=2^r*(2*i+1)) : x.testBit r=false := by
  have p := Nat.two_pow_pos r
  have eq : x/2^r=2*i := by
    rw [mul_comm] at h
    apply Nat.div_eq_of_lt_le
    · rw [add_mul,one_mul] at h;omega
    · omega
  rw [Nat.testBit_eq_decide_div_mod_eq,eq]
  simp

-- Display high to low. The last two bits are either 01 or 10.
def Pattern (z r : ℕ) :=
  z.testBit (r+2)=false ∧ (∀ i < r, z.testBit (i+2)=true) ∧
    ((z.testBit 1=false ∧ z.testBit 0=true) ∨ (z.testBit 1=true ∧ z.testBit 0=false))

theorem read_off {z r : ℕ} (bits : z%4=1 ∨ z%4=2)
    (x : ∃ i : ℕ, z/4+1=2^r*(2*i+1)) : Pattern z r := by
  obtain ⟨i,h⟩ := x
  have block := low_bits (x:=z/4) (t:=r) (show 2^r ∣ z/4+1 from ⟨2*i+1,h⟩)
  have zero := next_zero h
  refine ⟨by rw [Nat.testBit_add];exact zero,fun j l => ?_,?_⟩
  · rw [Nat.testBit_add]
    exact block j l
  · rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_zero]
    norm_num
    omega

theorem pattern {n b : ℕ} (h : Later n) (power : ways n 16=2^b) :
    Pattern (root b (length n+2)) (length n+14) :=
  read_off (quarters h power).1 (quarters h power).2

theorem giant_block {n : ℕ} (h : Later n) :
    let b := exponent 16 n
    let z := root (b%2) (b/2+(length n+2))
    33554406 ≤ length n+14 ∧ length n+14=n.log2-26 ∧ Pattern z (length n+14) := by
  obtain ⟨_,b,p⟩ := (power_iff _ _).mp h.1
  dsimp only [exponent]
  rw [p,Nat.log2_two_pow,←two_streams,Nat.mod_add_div]
  have v := (runway h).1
  refine ⟨by omega,?_,pattern h p⟩
  unfold length at *
  omega

end Window.Turn
