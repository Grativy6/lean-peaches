import FactorSplit
import ThinInterval
import QuadraticGap
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

variable {k n b h q L A H : ℕ}

def firstCut (L k : ℕ) := (L/64)*k
def cutoff (L k h : ℕ) := firstCut L k*2^h

/-- The parameter A describes the proposed scale n < (Ak)².
    The other parameters set a prime range and a sieve on it. -/
structure Budget (A h q L : ℕ) : Prop where
  pos : 0<A
  size : 512≤L
  span : 16384*(A*A)≤2^h
  density : Price (10*(h+2)) q
  reserve : 128*(q+1)*(A*A)≤L
  shapes : 2*move A*fall A≤L

theorem Budget.first (z : Budget A h q L) (k : ℕ) :
    k≤firstCut L k ∧ 64*firstCut L k≤L*k ∧ L*k≤128*firstCut L k := by
  have := z.size
  unfold firstCut
  rw [←mul_assoc,←mul_assoc]
  exact ⟨Nat.le_mul_of_pos_left _ (by omega),
    Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

theorem Budget.short_quotients (z : Budget A h q L) (pk : 0<k)
    (bound : n≤(A*k)*(A*k)) : (q+1)*(n/firstCut L k) ≤ k := by
  apply Nat.le_of_mul_le_mul_left _ pk
  apply Nat.le_of_mul_le_mul_left _ (show 0<L by have := z.size;omega)
  let P := firstCut L k
  calc
    _ = (q+1)*((L*k)*(n/P)) := by ring
    _ ≤ (q+1)*((128*P)*(n/P)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (z.first k).2.2)
    _ ≤ (q+1)*(128*((A*k)*(A*k))) := by
      rw [mul_assoc 128];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        ((Nat.mul_div_le ..).trans bound))
    _ = 128*(q+1)*(A*A)*(k*k) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ z.reserve

theorem Budget.long_quotients (z : Budget A h q L) (pk : 0<k)
    (bound : n≤(A*k)*(A*k)) : 128*(L*(n/cutoff L k h)) ≤ k := by
  let P := firstCut L k
  let Q := cutoff L k h
  have pa := z.pos
  apply Nat.le_of_mul_le_mul_left _ (show 0<A*A*k by positivity)
  apply Nat.le_of_mul_le_mul_left _ (show 0<128 by decide)
  calc
    _ = (16384*(A*A)*(L*k))*(n/Q) := by ring
    _ ≤ ((2^h)*(128*P))*(n/Q) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul z.span (z.first k).2.2)
    _ = 128*(Q*(n/Q)) := by unfold Q cutoff P;ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_div_le ..).trans (bound.trans_eq (by ring)))

theorem Budget.middle (z : Budget A h q L) (pk : 0<k) (qk : q≤k)
    (bound : n≤(A*k)*(A*k)) :
    10*(middleBand n k (firstCut L k) (2^h)).card≤k := by
  have u := (z.first k).1
  have t := middle_cost u (pk.trans_le u) (qk.trans u) z.density
    (le_refl (2^h)) (Nat.two_pow_pos _) n
  have e := z.short_quotients pk bound
  apply Nat.le_of_mul_le_mul_left _ (show 0<h+2 by omega)
  rw [←mul_assoc,mul_comm (h+2),add_mul h 2]
  rw [add_mul h 1] at t
  omega

theorem Budget.has_height (z : Budget A h q L) (small : H≤A*k) :
    128*H≤L*k := by
  have t : 128*A≤L := by
    have p := z.pos
    calc
      128*A ≤ 128*(q+1)*(A*A) := Nat.mul_le_mul
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos q)) (Nat.le_mul_of_pos_left _ p)
      _ ≤ _ := z.reserve
  exact (Nat.mul_le_mul_left _ small).trans (by
    rw [←mul_assoc];exact Nat.mul_le_mul_right _ t)

end Window.Beyond
