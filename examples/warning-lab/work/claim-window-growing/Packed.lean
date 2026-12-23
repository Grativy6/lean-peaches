import RemainderList
namespace Window.Growing

def mass : Code → ℕ
  | [] => 0
  | a::s => a.natAbs + mass s

def base : ℕ := 2^192
def pack : Code → ℤ
  | [] => 0
  | a::s => a+(base:ℤ)*pack s

theorem mass_plus (s t : Code) : mass (plus s t) ≤ mass s + mass t := by
  induction s generalizing t with
  | nil => simp [plus,mass]
  | cons a s ih =>
    cases t with
    | nil => simp [plus,mass]
    | cons b t =>
      rw [plus,mass,mass,mass]
      have := ih t
      have := Int.natAbs_add_le a b
      omega

theorem mass_times (a : ℤ) (s : Code) : mass (times a s) = a.natAbs*mass s := by
  induction s with
  | nil => simp [times,mass]
  | cons b s ih =>
    change mass (a*b::times a s)=_
    rw [mass,mass,ih,Int.natAbs_mul,Nat.mul_add]

theorem mass_prod (s t : Code) : mass (prod s t) ≤ mass s * mass t := by
  induction s with
  | nil => simp [prod,mass]
  | cons a s ih =>
    rw [prod,mass,Nat.add_mul]
    apply (mass_plus _ _).trans
    rw [mass_times,mass,Int.natAbs_zero,zero_add]
    exact Nat.add_le_add_left ih _

theorem pack_plus (s t : Code) : pack (plus s t)=pack s+pack t := by
  induction s generalizing t with
  | nil => simp [plus,pack]
  | cons a s ih =>
    cases t with
    | nil => simp [plus,pack]
    | cons b t => rw [plus,pack,pack,pack,ih];ring

theorem pack_times (a : ℤ) (s : Code) : pack (times a s)=a*pack s := by
  induction s with
  | nil => simp [times,pack]
  | cons b s ih =>
    change pack (a*b::times a s)=_
    rw [pack,pack,ih]
    ring

theorem pack_prod (s t : Code) : pack (prod s t)=pack s*pack t := by
  induction s with
  | nil => simp [prod,pack]
  | cons a s ih =>
    rw [prod,pack_plus,pack_times,pack,pack,ih]
    ring

-- A zero evaluation can hide carries unless the coefficients are bounded.
theorem inject_zero {s : Code} {p : ℕ} (x : ZMod p) (low : mass s < base) (h : pack s=0) :
    readAt x s=0 := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    rw [pack] at h
    rw [mass] at low
    have d : (base:ℤ) ∣ a := ⟨-pack t,by linarith⟩
    have small : a=0 := by
      by_contra bad
      have lim := Nat.le_of_dvd (Int.natAbs_pos.mpr bad) (Int.natAbs_dvd_natAbs.mpr d)
      rw [Int.natAbs_natCast] at lim
      omega
    rw [small,zero_add] at h
    have pos : (base:ℤ)≠0 := by exact_mod_cast (by decide : base≠0)
    rw [readAt,small,Int.cast_zero,ih (by omega) ((mul_eq_zero.mp h).resolve_left pos),mul_zero,zero_add]

inductive Plan where
  | leaf (s : Code)
  | add (a b : Plan)
  | mul (a b : Plan)

def expand : Plan → Code
  | .leaf s => s
  | .add a b => plus (expand a) (expand b)
  | .mul a b => prod (expand a) (expand b)

def budget : Plan → ℕ
  | .leaf s => mass s
  | .add a b => budget a+budget b
  | .mul a b => budget a*budget b

def packed : Plan → ℤ
  | .leaf s => pack s
  | .add a b => packed a+packed b
  | .mul a b => packed a*packed b

theorem plan_mass (a : Plan) : mass (expand a)≤budget a := by
  induction a with
  | leaf s => exact le_rfl
  | add a b h g => exact (mass_plus _ _).trans (Nat.add_le_add h g)
  | mul a b h g => exact (mass_prod _ _).trans (Nat.mul_le_mul h g)

theorem plan_packed (a : Plan) : pack (expand a)=packed a := by
  induction a with
  | leaf s => rfl
  | add a b h g => rw [packed,expand,pack_plus,h,g]
  | mul a b h g => rw [packed,expand,pack_prod,h,g]

def passPlan (p : ℕ) (a b : Plan) (w : Code) :=
  decide (budget a+budget b+p*mass w < base ∧ packed a=packed b+p*pack w)

theorem checked_plan {p : ℕ} {a b : Plan} {w : Code} (ok : passPlan p a b w=true)
    (x : ZMod p) : readAt x (expand a)=readAt x (expand b) := by
  rw [passPlan,decide_eq_true_eq] at ok
  let c := plus (plus (expand a) (times (-1) (expand b))) (times (-(p:ℤ)) w)
  have zero : pack c=0 := by
    unfold c
    rw [pack_plus,pack_plus,pack_times,pack_times,plan_packed,plan_packed,ok.2]
    ring
  have small : mass c < base := by
    apply lt_of_le_of_lt _ ok.1
    apply (mass_plus _ _).trans
    rw [mass_times,Int.natAbs_neg,Int.natAbs_natCast]
    apply Nat.add_le_add_right
    apply (mass_plus _ _).trans
    rw [mass_times,Int.natAbs_neg,Int.natAbs_one,one_mul]
    exact Nat.add_le_add (plan_mass a) (plan_mass b)
  have result := inject_zero x small zero
  unfold c at result
  rw [read_plus,read_plus,read_times,read_times,Int.cast_neg,Int.cast_neg,Int.cast_natCast,
    ZMod.natCast_self,neg_zero,zero_mul,add_zero,Int.cast_one,neg_one_mul,
    ←sub_eq_add_neg] at result
  exact sub_eq_zero.mp result

end Window.Growing
