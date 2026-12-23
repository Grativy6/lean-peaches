import PowerCost
import Primes
import LocalSweep
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 4096
variable {s k n : ℕ}

def width (s : ℕ) := 2^(s+8)
def h (s : ℕ) := 3*s+22
def start (s : ℕ) := 84*(s+8)
def error (s : ℕ) := (2*(9*(s+8)+1)*width s^9)^2
def capQ (s : ℕ) := 4*width s^22
def capA (s : ℕ) := width s^36
def bitsQ (s : ℕ) := 22*(s+8)+3
def bitsA (s : ℕ) := 36*(s+8)+1
def firstLimit (L k : ℕ) := (L/256)*k
def lastLimit (L k s : ℕ) := firstLimit L k * 2^h s

theorem built (s : ℕ) : 256≤width s :=
  Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8≤s+8)

theorem scale (s : ℕ) : width s=256*2^s := by rw [width,pow_add,mul_comm];rfl

theorem third (s : ℕ) : 4*2^h s=width s^3 := by
  rw [width,←pow_mul, show (s+8)*3=2+h s by unfold h;omega,pow_add]
  rfl

theorem tag (s : ℕ) : Sieve.Ticket (width s^9) (error s) (2*(h s+2)) := by
  rw [show 2*(h s+2)=6*(s+8) by unfold h;omega]
  exact Sieve.full s

theorem high_enough (s : ℕ) : (s+8)*338≤256*width s := by
  induction s with
  | zero => decide
  | succ s ih =>
    have e : width (s+1)=width s*2 := by unfold width;rw [show s+1+8=s+8+1 by omega,pow_succ]
    rw [e,←mul_assoc]
    exact le_trans (by nlinarith only : (s+1+8)*338≤(s+8)*338*2) (Nat.mul_le_mul_right _ ih)

structure Band (s k n : ℕ) : Prop where
  lower : width s^84≤k
  upper : k<(2*width s)^84
  box : n<(2^s*k)^2
  prior : k^2<256*n
  past : 3*k<n

theorem Band.large (r : Band s k n) : 2^672≤k := by
  have t := r.lower
  rw [width,←pow_mul] at t
  exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 672≤(s+8)*84)).trans t

theorem Band.scale_limit (r : Band s k n) : n≤width s^2*k^2 := by
  have le : 2^s≤width s := Nat.pow_le_pow_right (by decide) (by omega : s≤s+8)
  rw [←mul_pow]
  exact r.box.le.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ le) _)

theorem Band.depth (r : Band s k n) : 168*(s+8)<8+(n.log2+1) := by
  have prior := r.prior
  have large := Nat.pow_le_pow_left r.lower 2
  have bound : (2:ℕ)^(168*(s+8)) < 2^(8+(n.log2+1)) := by
    rw [pow_add 2 8]
    apply lt_of_le_of_lt _ (prior.trans_le (Nat.mul_le_mul_left 256 (Nat.lt_log2_self.le)))
    simpa only [width,←pow_mul,show (s+8)*84*2=168*(s+8) by ring] using large
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp bound

theorem Band.height (r : Band s k n) : 1280≤n.log2+1 ∧ n.log2+1≤256*width s := by
  have long := r.large
  have past := r.past
  have cap : 2*width s≤width s^2 := by
    rw [pow_two];exact Nat.mul_le_mul_right _ (le_trans (by decide) (built _))
  have e := r.upper.trans_le (Nat.pow_le_pow_left cap _)
  have vol : n < 2^((s+8)*338) := by
    calc
      _ ≤ _ := r.scale_limit
      _ < width s^2*((width s^2)^84)^2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left e (by decide))
          (pow_pos (by have := built s;omega) _)
      _ = width s^338 := by ring
      _ = _ := by rw [width,pow_mul 2 (s+8)]
  have high := (Nat.log2_lt (by omega : n≠0)).mpr vol
  exact ⟨by have := r.depth;omega,(show n.log2+1≤(s+8)*338 by omega).trans (high_enough s)⟩

theorem Band.cuts (r : Band s k n) :
    let P := firstLimit (n.log2+1) k
    5*k≤P ∧ 256*P≤(n.log2+1)*k ∧ (n.log2+1)*k≤512*P ∧ P≤width s*k := by
  have := r.height
  dsimp only [firstLimit];rw [←mul_assoc,←mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega),
    Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

end Window.BlockPrice
