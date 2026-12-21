import Wake

/- The ripple rides every later slope. At pulses 15 and 17 the change
   in the remaining level reverses sign and is multiplied by 24. -/
noncomputable section
namespace Flow
open Wake Travel Leaky Bucket Drain Edges

def shift (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (match plan i with
    | .dry => speed * shift z i
    | .slope => -24 * speed * shift z i + z i
    | .full => speed * shift z i + z i)

theorem add_shift {t z : ℕ → ℝ} {f : ℝ} (ht : permitted t) (hz : guarded z)
    (hf : source f) (n : ℕ) (hn : n ≤ 17) :
    Wake.level f t z n = states 25 f t n + shift z n := by
  induction n with
  | zero => simp [Wake.level,states,trace,shift]
  | succ i ih =>
    have p := behavior (stable ht hz hf (j:=i) hn).1
    rw [Wake.step,p.2,kick]
    simp only [p.1]
    rw [incoming,ih (by omega),Travel.level ht hn hf,shift]
    cases plan i <;> simp [act] <;> ring

def plus (z : ℕ → ℝ) :=
  576 * (speed^15*z 1 + speed^13*z 3 + speed^11*z 5 + speed^9*z 7 +
    speed^7*z 9 + speed^5*z 11 + speed^3*z 13) + z 16

def minus (z : ℕ → ℝ) := 24 * (speed^2*z 14 + speed*z 15)
def P := plus (fun _ => 1)
def N := minus (fun _ => 1)

theorem ten_weights (z : ℕ → ℝ) : shift z 17 = plus z - minus z := by
  norm_num [shift,plan,plus,minus]
  ring

theorem sizes : 4011.6246 < P ∧ P < 4011.6247 ∧
    47.9574 < N ∧ N < 47.9575 ∧ 4059.58212836 < P+N ∧ P+N < 4059.58212837 := by
  norm_num [P,N,plus,minus,speed,Tubes.rate,Cross.splitRate,Tubes.S]

theorem monotone {z w : ℕ → ℝ} (h : ∀ i, z i ≤ w i) :
    plus z ≤ plus w ∧ minus z ≤ minus w := by
  have pos : 0 ≤ speed := Cross.valid_split.1
  unfold plus minus
  constructor <;> gcongr <;> apply h

/-- m = 1 allows either sign, m = 0 only permits water to return.
    Each closing may have its own error. -/
def band (m d : ℝ) (z : ℕ → ℝ) := ∀ i, -(m*d) ≤ z i ∧ z i ≤ d
def up (m : ℝ) := P + m*N
def down (m : ℝ) := N + m*P
def allowed (m : ℝ) := 0 ≤ m ∧ m ≤ 1
def small (d : ℝ) := 0 ≤ d ∧ d ≤ 0.0000001

theorem pos {m : ℝ} (hm : allowed m) : 0 < up m ∧ 0 < down m := by
  obtain ⟨p,_,q,_⟩ := sizes
  unfold up down
  constructor <;> nlinarith [hm.1]

theorem guard_band {z : ℕ → ℝ} {m d : ℝ} (hm : allowed m) (hd : small d)
    (hz : band m d z) : guarded z := by
  intro i
  rw [abs_le]
  have l := mul_le_of_le_one_left hd.1 hm.2
  constructor <;> linarith [(hz i).1,(hz i).2,hd.2]

theorem bounds {z : ℕ → ℝ} {m d : ℝ} (hz : band m d z) :
    -(down m*d) ≤ shift z 17 ∧ shift z 17 ≤ up m*d := by
  have l := monotone (z:=fun _ => -(m*d)) (w:=z) (fun i => (hz i).1)
  have r := monotone (z:=z) (w:=fun _ => d) (fun i => (hz i).2)
  rw [ten_weights]
  unfold down up P N
  unfold plus minus at *
  constructor <;> linarith [l.1,l.2,r.1,r.2]

def pattern (x y : ℝ) (i : ℕ) := if i = 14 ∨ i = 15 then y else x

theorem extreme (x y : ℝ) : shift (pattern x y) 17 = P*x - N*y := by
  rw [ten_weights]
  norm_num [P,N,plus,minus,pattern]
  ring

theorem reach {m d : ℝ} (hm : allowed m) (hd : 0 ≤ d) :
    (∃ z, band m d z ∧ shift z 17 = up m * d) ∧
    (∃ z, band m d z ∧ shift z 17 = -(down m * d)) := by
  have q : -(m*d) ≤ d := by linarith [mul_nonneg hm.1 hd]
  refine ⟨⟨pattern d (-(m*d)),?_,?_⟩,⟨pattern (-(m*d)) d,?_,?_⟩⟩
  · intro i;unfold pattern;split <;> constructor <;> linarith
  · rw [extreme,up];ring
  · intro i;unfold pattern;split <;> constructor <;> linarith
  · rw [extreme,down];ring

theorem shared {m d : ℝ} (hm : allowed m) (hd : small d) {z : ℕ → ℝ} (hz : band m d z)
    {t v : ℕ → ℝ} (ht : permitted t) (hv : permitted v) :
    Wake.level a t z 17 - Wake.level b v z 17 =
      states 25 a t 17 - states 25 b v 17 := by
  have h := guard_band hm hd hz
  rw [add_shift ht h (Or.inl rfl) 17 le_rfl,add_shift hv h (Or.inr rfl) 17 le_rfl]
  ring

end Flow
