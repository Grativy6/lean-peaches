import Climb
import Price

/- Allow a different initial input width and output valuation at
   each root. Neither width is required to be zero. -/
namespace Window.Rung
open Window.K Window.Warning Window.Samples Window.Census

structure Seed where
  r : ℕ
  a : ℕ
  v : ℕ
deriving DecidableEq, Repr

def step (k : ℕ) (s : Seed) := stride k.log2 s.a

def Fits (k : ℕ) (s : Seed) (n : ℕ) := n ≡ s.r [MOD step k s]

structure Live (k : ℕ) (s : Seed) : Prop where
  small : s.r < step k s
  floor : s.a ≤ s.v
  smooth : Stable k k.log2 s.a s.r s.v
  zero : 2^s.v ∣ ways s.r k

def up (k : ℕ) (s : Seed) (j : ℕ) : Seed :=
  let q := 2^(j+1)
  let t := chooseHigh k k.log2 s.a s.r s.v (j+1)
  ⟨s.r+step k s*t, s.a+q, s.v+q⟩

def lift (k : ℕ) (s : Seed) : ℕ → Seed
  | 0 => s
  | j+1 => up k (lift k s j) j

theorem advance (k : ℕ) (s : Seed) (j : ℕ) :
    (lift k s j).a = s.a+precision j ∧ (lift k s j).v=s.v+precision j := by
  induction j with
  | zero => simp [lift,precision]
  | succ j ih =>
    rw [lift,up,precision_next]
    have t : precision j + 2 = 2^(j+1) := Nat.sub_add_cancel
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j+1))
    dsimp only
    omega

theorem step_eq (k : ℕ) (s : Seed) (j : ℕ) :
    step k (lift k s j) = step k s * 2^precision j := by
  rw [step,(advance k s j).1,step,stride,stride,←pow_add,Nat.add_assoc]

theorem higher (k : ℕ) (s : Seed) (j : ℕ) :
    step k (up k s j) = step k s * 2^(2^(j+1)) := by
  unfold step stride up
  dsimp only
  rw [←pow_add,Nat.add_assoc]

theorem Live.upward {k : ℕ} {s : Seed} (h : Live k s) (hk : 0<k) (j : ℕ)
    (room : s.v+2^(j+1) ≤ 2*s.a+2) : Live k (up k s j) := by
  let t := chooseHigh k k.log2 s.a s.r s.v (j+1)
  have hi := (Window.Binary.top _ hk).2
  constructor
  · rw [higher]
    change s.r+step k s*t < _
    have lt : t < 2^(2^(j+1)) := chooseHigh_lt _ _ _ _ _ _
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ lt)
    rw [Nat.mul_succ,Nat.add_comm s.r]
    exact Nat.add_lt_add_left h.small _
  · exact Nat.add_le_add_right h.floor _
  · exact ((h.smooth.move hi t).lift hi _)
  · exact h.smooth.chooseHigh_ok hi _ room h.zero

theorem Live.all {k : ℕ} {s : Seed} (h : Live k s) (hk : 0<k) (j : ℕ) :
    Live k (lift k s j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    apply ih.upward hk
    obtain ⟨l,r⟩ := advance k s j
    have t : precision j+2=2^(j+1) := Nat.sub_add_cancel
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j+1))
    have v := h.smooth.1
    omega

theorem nested (k : ℕ) (s : Seed) (j : ℕ) : Fits k s (lift k s j).r := by
  induction j with
  | zero => exact Nat.ModEq.refl _
  | succ j ih =>
    rw [lift]
    apply Nat.ModEq.trans _ ih
    unfold up
    dsimp only
    rw [step_eq,Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _

theorem index_of {k n : ℕ} {s : Seed} (h : Live k s) (e : Fits k s n) :
    ∃ t, n = s.r + step k s*t := by
  have low : n%step k s=s.r := Eq.trans e (Nat.mod_eq_of_lt h.small)
  exact ⟨n/step k s, by rw [←low,Nat.mod_add_div]⟩

theorem reconstruct {k n : ℕ} {s : Seed} (h : Live k s) (hk : 0<k)
    (match0 : Fits k s n) (j : ℕ) :
    2^(s.v+precision j) ∣ ways n k ↔
      n % step k (lift k s j) = (lift k s j).r := by
  obtain ⟨x,hx⟩ := index_of h match0
  obtain ⟨z,hz⟩ := index_of h (nested k s j)
  have v := h.all hk j
  have d := v.zero
  rw [(advance k s j).2] at d
  have read : 2^(s.v+precision j) ∣ ways n k ↔
      ways n k ≡ ways (lift k s j).r k [MOD 2^(s.v+precision j)] := by
    rw [Nat.ModEq,Nat.mod_eq_zero_of_dvd d,Nat.dvd_iff_mod_eq_zero]
  rw [read]
  constructor
  · intro eq
    have p := h.smooth.precision (Window.Binary.top _ hk).2 x z (precision j)
    rw [hx,hz] at eq
    have same := (p.mp eq).mul_left' (c:=step k s)
    rw [←step_eq] at same
    have u : n ≡ (lift k s j).r [MOD step k (lift k s j)] := by
      rw [hx,hz]
      exact same.add_left _
    exact Eq.trans u (Nat.mod_eq_of_lt v.small)
  · intro eq
    have u : n ≡ (lift k s j).r [MOD step k (lift k s j)] :=
      Eq.trans eq (Nat.mod_eq_of_lt v.small).symm
    rw [step_eq,hx,hz] at u
    have e := Nat.ModEq.mul_left_cancel' (show step k s ≠ 0 from (Nat.two_pow_pos _).ne')
      (Nat.ModEq.add_left_cancel' s.r u)
    rw [hx,hz]
    exact (h.smooth.precision (Window.Binary.top _ hk).2 x z (precision j)).mpr e

end Window.Rung
