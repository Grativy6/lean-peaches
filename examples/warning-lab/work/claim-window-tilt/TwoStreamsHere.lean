import SquareSignal
namespace Window.Turn
open Window.K Window.Warning

theorem exponent_limit {n b u : ℕ} (h : Later n) (e : ways n 16=2^b) (low : n<2^u) :
    b<16*u := by
  have cap := (power_window h.1 h.2).2.trans (upper_power low (beyond h.1 h.2).2)
  rw [at_center,e,Nat.cast_pow,Nat.cast_ofNat,add_comm (16*u),pow_add] at cap
  have size : (2:ℤ)^16≤norm 16 := by decide +kernel
  have a := (mul_le_mul_of_nonneg_right size (show (0:ℤ)≤2^b by positivity)).trans_lt cap
  exact (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp (lt_of_mul_lt_mul_left a (by positivity))

theorem single_stream {n j s D : ℕ} (h : Later n) (p : ways n 16=2^(j+2*s))
    (fits : s+64≤D) : ones (root j D) 6 ≠ 0 := by
  have u := low_ones h p
  rw [two_streams] at u
  let i := D-(s+64)
  have e : root j D / 2^i=root j (s+64) := by
    have w := drop_bits j (s+64) i
    rwa [show s+64+i=D by unfold i;omega] at w
  have z := marked (x:=root j D) i (by decide : 2^6≤64)
    (by rw [e];exact u)
  intro zero
  rw [zero] at z
  simp at z

def Clean (D : ℕ) := ones (root 0 D) 6=0 ∧ ones (root 1 D) 6=0

theorem excludes {u D : ℕ} (screen : Clean D) (fits : 8*u+64≤D)
    (n : ℕ) (low : n<2^u) : Extra n 16 ↔ n=33 := by
  refine ⟨fun a => ?_,fun e => e.symm ▸ halfway 16⟩
  by_contra other
  have h : Later n := ⟨a,other⟩
  obtain ⟨_,b,p⟩ := (power_iff _ _).mp a
  have hi := exponent_limit h p low
  rw [←Nat.mod_add_div b 2] at p
  have e := single_stream h p (by omega : b/2+64≤D)
  rcases (by omega : b%2=0 ∨ b%2=1) with q|q
  · rw [q] at e
    exact e screen.1
  · rw [q] at e
    exact e screen.2

-- The exact square inequalities below verify the generated word.
-- The mathematical correctness of the screen does not depend on
-- convergence of this particular approximation routine.
def newton (a : ℕ) : ℕ → ℕ
  | 0 => Nat.sqrt (4*a)
  | j+1 =>
    let u := newton a j <<< (2^j)
    (u+(a <<< (2^(j+2)))/u)/2

def seed (j : ℕ) := base*2^j*2^128
def precision (t : ℕ) := 2^t+64
def verifyWord (j t : ℕ) :=
  let y := newton (seed j) t
  let z := seed j <<< (2^(t+1))
  decide (y*y≤z ∧ z<(y+1)*(y+1) ∧ ones y 6=0)

theorem root_eq (y z : ℕ) :
    decide (y*y≤z ∧ z<(y+1)*(y+1) ∧ ones y 6=0)=true ↔
    y=Nat.sqrt z ∧ ones (Nat.sqrt z) 6=0 := by
  rw [decide_eq_true_eq,←Nat.le_sqrt,←Nat.sqrt_lt]
  constructor
  · rintro ⟨l,u,v⟩
    have eq := le_antisymm l (Nat.le_of_lt_succ u)
    exact ⟨eq,eq ▸ v⟩
  · rintro ⟨e,w⟩
    rw [e]
    exact ⟨le_rfl,Nat.lt_succ_self _,w⟩

theorem word_iff (j t : ℕ) :
    verifyWord j t=true ↔ newton (seed j) t=root j (precision t) ∧
      ones (root j (precision t)) 6=0 := by
  let y := newton (seed j) t
  let z := seed j <<< (2^(t+1))
  have exact_square : Nat.sqrt z=root j (precision t) := by
    unfold z root seed precision
    rw [Nat.shiftLeft_eq,mul_assoc,←pow_add,←pow_mul]
    rw [show 128+2^(t+1)=(2^t+64)*2 by rw [pow_succ];omega]
  have h := root_eq y z
  rw [exact_square] at h
  exact h

theorem combine {t : ℕ} (a : verifyWord 0 t=true) (b : verifyWord 1 t=true) :
    Clean (precision t) :=
  ⟨((word_iff _ _).mp a).2,((word_iff _ _).mp b).2⟩

end Window.Turn
