import DeepVerdict

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

/-- The two unit choices (1,0) and (0,1) give loss and pending
    counts. Every divided pair contributes zero to both. -/
def value (g w : ℕ) : Verdict → ℕ
  | .lost => g
  | .divided => 0
  | .pending => w

def total (x a d m y t g w : ℕ) :=
  ∑ i ∈ range (4^t), value g w (watch (extend x (widthAt d m) i) a d m y t)

def count (x a d m y t : ℕ) (state : Verdict) :=
  ((range (4^t)).filter
    (fun i => watch (extend x (widthAt d m) i) a d m y t=state)).card

theorem losses (x a d m y t : ℕ) : total x a d m y t 1 0=count x a d m y t .lost := by
  rw [total,count,card_filter]
  apply sum_congr rfl
  intro i _
  cases watch (extend x (widthAt d m) i) a d m y t <;> simp [value]

theorem waiting (x a d m y t : ℕ) : total x a d m y t 0 1=count x a d m y t .pending := by
  rw [total,count,card_filter]
  apply sum_congr rfl
  intro i _
  cases watch (extend x (widthAt d m) i) a d m y t <;> simp [value]

theorem empty_count (x a d m y g w : ℕ) : total x a d m y 0 g w=w := by
  simp [total,watch,value]

theorem extension (x e : ℕ) (i : ℕ) (low : i < 4) (j : ℕ) :
    extend x e (i+4*j)=extend (extend x e i) (e+2) j := by
  rw [extend,extend,Nat.mod_eq_of_lt (short_extension x e low),extend,pow_add]
  ring

theorem fours (f : ℕ → ℕ) (t : ℕ) :
    ∑ j ∈ range (4*t), f j=∑ i ∈ range 4, ∑ j ∈ range t, f (i+4*j) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ (n:=n),sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => congrArg f (Nat.add_comm _ _)

def part (x a d m y t g w i : ℕ) :=
  ∑ j ∈ range (4^t),
    value g w (watch (extend x (widthAt d m) (i+4*j)) a d m y (t+1))

theorem by_digit (x a d m y t g w : ℕ) :
    total x a d m y (t+1) g w=∑ i ∈ range 4, part x a d m y t g w i := by
  rw [total,pow_succ',fours]
  rfl

theorem Rule.lane (rule : Rule x a d m y u v) (lt : i < 4) (j : ℕ) :
    pairAt (extend x (widthAt d m) (i+4*j)) a d m y=outcome u v i := by
  rw [rule.rule _ (stays _ _ _),highBits,extend,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

theorem Rule.part_eq (rule : Rule x a d m y u v) (lt : i < 4)
    (pos : 1 ≤ m) (t g w : ℕ) :
    part x a d m y t g w i =
    if outcome u v i=(3,1) then total (child x d m i) a d (m+1) y t g w
    else if outcome u v i=(1,3) then total (child x d m i) a d (m+1) (y+2^m) t g w
    else if outcome u v i=(1,1) then 4^t*g else 0 := by
  unfold part
  simp only [watch,rule.lane lt]
  split_ifs <;> simp [total,value,width_next _ pos,extension _ _ _ lt,child]

end Stripes.Deep
