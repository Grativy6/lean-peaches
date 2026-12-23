import Lanes
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {k n b D Q L H T W : ℕ}

def bill (n k b Q D : ℕ) : ℕ :=
  ∑ j∈Icc 1 (n/Q), (n-b-j).divisors.card*(k/(D+1)/j+1)

theorem charge (h : Later k n b) (cut : k≤Q) (D : ℕ) :
    (late n k Q D).card ≤ bill n k b Q D := by
  have maps : Set.MapsTo (fun p => n/p) ↑(late n k Q D) ↑(Icc 1 (n/Q)) :=
    fun _ hp => (late_rules h cut hp).2.2.1
  rw [card_eq_sum_card_fiberwise maps]
  exact sum_le_sum fun _ hj => one_quotient h cut D (mem_Icc.mp hj).1

theorem charge_bound (h : Later k n b) (cut : k≤Q) (D : ℕ)
    (size : n≤H*H) (height : H<2^L) (bits : n/Q<2^W)
    (limit : ∀ m≤n, m.divisors.card≤T) :
    bill n k b Q D ≤ 2*(L*(n/Q)+H)+ T*(W*(k/(D+1))) := by
  have big := h.large
  have room := h.has_room
  have small : n/Q<n-b := by
    have le : n/Q≤n/k := Nat.div_le_div_left cut (by omega)
    omega
  have a := sum_tau small ((Nat.sub_le ..).trans size) height
  have c := harmonic bits (k/(D+1))
  simp only [bill,mul_add,mul_one,sum_add_distrib]
  rw [add_comm,←mul_add 2]
  apply Nat.add_le_add a
  apply le_trans _ (Nat.mul_le_mul_left T c)
  rw [mul_sum]
  exact sum_le_sum fun i _ =>
    Nat.mul_le_mul_right _ (limit _ ((Nat.sub_le ..).trans (Nat.sub_le ..)))

def shortProd (D : ℕ) := ∏ i∈Icc 1 D, (2^i-1)

theorem short_pos (D : ℕ) : 0<shortProd D := by
  apply prod_pos
  intro i hi
  have e : 2^1≤(2:ℕ)^i := Nat.pow_le_pow_right (by decide) (mem_Icc.mp hi).1
  omega

def triangle (d : ℕ) := (d+1)*d/2

theorem small_triangle (d : ℕ) : triangle d≤d*d := by
  rw [triangle,add_mul,one_mul]
  have e : d≤d*d := by nlinarith
  omega

theorem short_bound (D : ℕ) : shortProd D≤2^triangle D := by
  calc
    _ ≤ ∏ i ∈ Icc 1 D, (2:ℕ)^i := prod_le_prod fun i _ => Nat.sub_le _ _
    _ ≤ ∏ i ∈ range (D+1), (2:ℕ)^i := prod_le_prod_of_subset_of_one_le
        (fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2))
        (fun i _ _ => Nat.two_pow_pos i)
    _ = _ := by rw [prod_pow_eq_pow_sum _ (fun i => i),sum_range_id,Nat.add_sub_cancel,triangle]

theorem short_charge {s : Finset ℕ} (above : ∀ p∈s, p.Prime ∧ p≠2 ∧ cycleAt p≤D) :
    (∏ p∈s,p) ≤ 2^triangle D := by
  apply le_trans _ (short_bound D)
  apply Nat.le_of_dvd (short_pos D)
  apply prod_primes_dvd _ (fun p hp => (above p hp).1.prime)
  intro p hp
  obtain ⟨pr,odd,period⟩ := above p hp
  obtain ⟨pos,dv,_⟩ := prime_cycle pr (pr.odd_of_ne_two odd)
  exact dv.trans (dvd_prod_of_mem (fun i : ℕ => 2^i-1) (mem_Icc.mpr ⟨pos,period⟩))

end Window.FactorGap
