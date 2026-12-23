import SparsePanel
import Lanes
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

variable {k n P q R B j h : ℕ}

def Price (R q : ℕ) := ∀ ⦃a t : ℕ⦄ ⦃s : Finset ℕ⦄,
  (∀ p∈s, p.Prime ∧ q<p ∧ a≤p ∧ p<a+t) → R*s.card ≤ t+q

theorem wheel_price (R : ℕ) : Price R (wheel R) :=
  fun _ _ _ => sparse (wheel_ok R).1 (wheel_ok R).2

theorem one_band {s : Finset ℕ} (pj : 0<j) (thin : Price R q)
    (spec : ∀ p∈s, p.Prime ∧ q<p ∧ n/p=j ∧ n%p<k) :
    R*s.card ≤ k/j+(q+1) := by
  have l : R*s.card ≤ k/j+1+q := by
    apply thin (a:=n/j-k/j)
    intro p hp
    obtain ⟨pr,gt,e,r⟩ := spec p hp
    have eq := Nat.mod_add_div n p
    rw [e] at eq
    have a : p≤n/j := (Nat.le_div_iff_mul_le pj).mpr (by omega)
    have b : n/j < p+(k/j+1) := by
      rw [Nat.div_lt_iff_lt_mul pj,add_mul,add_mul,one_mul]
      have l := Nat.div_add_mod k j
      rw [mul_comm j] at l
      have g := Nat.mod_lt k pj
      omega
    exact ⟨pr,gt,by omega,by omega⟩
  omega

def middleBand (n k P B : ℕ) :=
  (n.choose k).primeFactors.filter (fun p => P<p ∧ p≤P*B)

theorem harmonic_band (r k h : ℕ) (pos : 0<r) :
    ∑ i∈Ico r (r*2^h), k/i ≤ h*k := by
  induction h with
  | zero => simp
  | succ h ih =>
    have v : r≤r*2^h := Nat.le_mul_of_pos_right r (Nat.two_pow_pos _)
    have extra : r*2^h≤r*2^(h+1) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [←sum_Ico_consecutive _ v extra,Nat.succ_mul]
    apply Nat.add_le_add ih
    calc
      _ ≤ ∑ _ ∈ Ico (r*2^h) (r*2^(h+1)), k/(r*2^h) :=
        sum_le_sum fun _ hi => Nat.div_le_div_left (mem_Ico.mp hi).1 (pos.trans_le v)
      _ = r*2^h*(k/(r*2^h)) := by
        rw [sum_const,Nat.card_Ico,smul_eq_mul,pow_succ,←mul_assoc,
          show r*2^h*2-r*2^h=r*2^h by omega]
      _ ≤ k := Nat.mul_div_le _ _

theorem compressed_band (n k : ℕ) (_pos : 0<P) (span : B≤2^h) (pb : 0<B) :
    (∑ i∈Ioc (n/(P*B)) (n/P),k/i) ≤ h*k := by
  let r := n/(P*B)+1
  have less : n/P < r*B := by
    rw [←Nat.div_lt_iff_lt_mul pb,Nat.div_div_eq_div_mul];exact Nat.lt_succ_self _
  have sub : Ioc (n/(P*B)) (n/P) ⊆ Ico r (r*2^h) := by
    intro i hi
    obtain ⟨l,u⟩ := mem_Ioc.mp hi
    exact mem_Ico.mpr ⟨l,u.trans_lt (less.trans_le (Nat.mul_le_mul_left _ span))⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
    (harmonic_band _ _ h (Nat.succ_pos _))

theorem middle_cost (kn : k≤P) (pos : 0<P) (pq : q≤P)
    (thin : Price R q) (span : B≤2^h) (pb : 0<B) (n : ℕ) :
    R*(middleBand n k P B).card ≤ (h+1)*k+(q+1)*(n/P) := by
  let s := middleBand n k P B
  let J := n/(P*B)
  let U := n/P
  -- Both boundary primes and quotients at the lower endpoint must be retained.
  have maps : Set.MapsTo (fun p => n/p) (↑s) ↑(Icc (max 1 J) U) := by
    intro p hp
    obtain ⟨mem,gt,top⟩ := mem_filter.mp hp
    obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp mem
    have fit := Nat.le_of_not_gt (fun l => nz (Nat.choose_eq_zero_of_lt l))
    exact mem_Icc.mpr ⟨max_le (Nat.div_pos (prime_location fit pr dv) pr.pos)
      (Nat.div_le_div_left top pr.pos),Nat.div_le_div_left gt.le pos⟩
  rw [card_eq_sum_card_fiberwise maps,mul_sum]
  have first : ∑ i∈Icc (max 1 J) U, k/i ≤ (h+1)*k := by
    have sub : Icc (max 1 J) U ⊆ insert (max 1 J) (Ioc J U) := by
      intro i hi;rw [mem_Icc] at hi;rw [mem_insert,mem_Ioc];omega
    have p := sum_le_sum_of_subset_of_nonneg (f:=fun i => k/i) sub
      (fun _ _ _ => Nat.zero_le _)
    have g : (∑ i∈insert (max 1 J) (Ioc J U), k/i) ≤ k/(max 1 J)+∑ i∈Ioc J U,k/i := by
      by_cases hm : max 1 J ∈ Ioc J U
      · rw [insert_eq_of_mem hm]; exact Nat.le_add_left _ _
      rw [sum_insert hm]
    rw [Nat.succ_mul,add_comm]
    exact p.trans (g.trans (Nat.add_le_add (Nat.div_le_self _ _)
      (compressed_band n k pos span pb)))
  apply le_trans _ (Nat.add_le_add first (Nat.mul_le_mul_left (q+1)
    (show (Icc (max 1 J) U).card ≤ U by simp)))
  rw [mul_comm (q+1),←smul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  apply one_band (n:=n) (by have := (mem_Icc.mp hj).1;omega) thin
  intro p hp
  obtain ⟨a,e⟩ := mem_filter.mp hp
  obtain ⟨m,gt,_⟩ := mem_filter.mp a
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
  exact ⟨pr,pq.trans_lt gt,e,small_remainder pr (kn.trans_lt gt) dv⟩

end Window.Beyond
