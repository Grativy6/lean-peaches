import LowWitness
import SmallConstant

noncomputable section
namespace Window.Shorter
open Polynomial Window.FiniteHits Window.Slots Window.Settling Window.Roots Finset

def start (k : ℕ) := (48*k.log2+128)*k + 6*k.log2+24
def width (k t : ℕ) := 4*k*t
def input (k t : ℕ) := 3*((width k t+1)*(perStep k+2)+2)
def bits (k t : ℕ) := input k t+1

variable {k t u v : ℕ}

theorem scale_range (hk : 16≤k) :
    40*samples k≤start k ∧ start k≤48*samples k := by
  have a := (Nat.lt_two_pow_self (n:=k.log2)).trans_le (Nat.log2_self_le (by omega : k≠0))
  unfold start samples
  constructor <;> nlinarith

theorem fee_room (hk : 16≤k) (large : start k≤u) :
    16*cutoff k≤k*u ∧ 32*Window.Difference.cost k≤k*u := by
  have h : 4≤k.log2 := (Nat.le_log2 (by omega : k≠0)).mpr hk
  have w : 7*k ≤ samples k := Nat.mul_le_mul_right k (by omega : 7≤k.log2+3)
  have cost := sample_eq k
  have a : 4*rate k ≤ 5*samples k := by unfold rate;omega
  have b : 4*cutoff k ≤ 5*samples k*(2*k) := by
    rw [cutoff,←Nat.mul_assoc]
    exact Nat.mul_le_mul a (Nat.sub_le _ _)
  have f := (scale_range hk).1.trans large
  have eq := Nat.mul_le_mul_left k f
  have v := Nat.le_mul_of_pos_left u (by omega : 0<k)
  constructor
  · nlinarith only [b,eq]
  · omega

-- This scale choice works for every ratio of the two logarithms above
-- the paid minimum. No cutoff between a short and a long case.
theorem scale_choice (hk : 16≤k) (pos : 0<u) (gap : 29*(k*u)≤32*v) :
    ∃ t : ℕ, 2≤t ∧ 5*(t*u)≤v ∧ 2*(v+1)≤15*(t*u) := by
  let t := v/(5*u)
  have den : 0<5*u := by omega
  have h := Nat.mul_le_mul_right u hk
  have low : 2≤t := (Nat.le_div_iff_mul_le den).mpr (by omega)
  have upper : v < (t+1)*(5*u) :=
    lt_of_not_ge fun ge => (Nat.lt_succ_self t).not_ge ((Nat.le_div_iff_mul_le den).mpr ge)
  have big := Nat.mul_le_mul_right u low
  have lower : t*(5*u)≤v := Nat.div_mul_le_self _ _
  refine ⟨t,low,by nlinarith only [lower],?_⟩
  nlinarith only [upper,big]

theorem fit (ht : 2≤t) (large : start k≤u) :
    2*bits k t+2*width k t+2 < t*u := by
  have a := Nat.mul_le_mul_left t large
  have b := Nat.mul_le_mul_right (6*k.log2+24) ht
  unfold bits input perStep width
  unfold start at a
  nlinarith only [a,b]

theorem scaled_pair (hk : 16≤k) (t : ℕ) :
    ∃ A B : ℤ[X], Box A (width k t) (2^bits k t) ∧ Box B (width k t) (2^bits k t) ∧
      (A≠0 ∨ B≠0) ∧ Diagonal (cleared k) (6*t) A B := by
  apply tight_pair (k:=k) (d:=width k t) (m:=6*t) (L:=input k t) (by omega) rfl
  have a : 0<(4*k*t+1)*(perStep k+2)+2 := by omega
  unfold input width
  nlinarith only [a]

theorem nonzero_value {x y : ℕ} {A B : ℤ[X]} (hk : 16≤k) (ht : 2≤t)
    (px : 0<x) (large : start k ≤ x.log2)
    (p : Box A (width k t) (2^bits k t)) (q : Box B (width k t) (2^bits k t))
    (ne : A≠0 ∨ B≠0) (diag : Diagonal (cleared k) (6*t) A B) :
    ∃ j≤t, (hasseDeriv j (A+C (y:ℤ)*B)).eval (x:ℤ) ≠ 0 := by
  obtain ⟨s,full,zeros⟩ := ordinary_roots (by omega : 2≤k)
  have small : width k t < (s.card-1)*(6*t) := by
    rw [full,width,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact survives y p q (wr_ne zeros diag ne p.deg q.deg small) px (fit ht large)

end Window.Shorter
