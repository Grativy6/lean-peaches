import ForcedCycle
import IntervalPairs
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {k n b j d D Q p : ℕ} {s : Finset ℕ}

theorem remainder_class (hp : 1≤p) (eq : n/p=j) (dv : d∣p-1) :
    n%p ≡ n-j [MOD d*j] := by
  have e : n%p+p*j=n := eq ▸ Nat.mod_add_div n p
  have sub : n-j=n%p+(p-1)*j := by rw [Nat.sub_mul,one_mul];have := Nat.mul_le_mul_right j hp;omega
  rw [sub,Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  exact Nat.mul_dvd_mul_right dv _

theorem capacity (pj : 0<j) (pd : D<d)
    (spec : ∀ p∈s, 1≤p ∧ n/p=j ∧ n%p<k ∧ d∣p-1) :
    s.card ≤ k/(D+1)/j + 1 := by
  apply decode_bound (f:=fun p => n%p/(d*j))
  · intro p hp
    rw [←Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right ((Nat.div_le_div_right
      (spec _ hp).2.2.1.le).trans (Nat.div_le_div_left pd (Nat.succ_pos _)))
  intro p hp q hq e
  obtain ⟨pp,u,_,dp⟩ := spec _ hp
  obtain ⟨pq,v,_,dq⟩ := spec _ hq
  have re := same_strip (remainder_class pp u dp) (remainder_class pq v dq) e
  have left := Nat.mod_add_div n p
  have right := Nat.mod_add_div n q
  rw [u,re] at left
  rw [v] at right
  exact Nat.eq_of_mul_eq_mul_right pj (Nat.add_left_cancel (left.trans right.symm))

def late (n k Q D : ℕ) :=
  (n.choose k).primeFactors.filter (fun p => Q<p ∧ D<cycleAt p)

theorem late_rules (H : Later k n b) (cut : k≤Q) (h : p∈late n k Q D) :
    1≤p ∧ n%p<k ∧ n/p∈Icc 1 (n/Q) ∧ D<cycleAt p ∧
      cycleAt p ∣ p-1 ∧ cycleAt p∈(n-b-n/p).divisors := by
  have big := H.large
  have fit := H.past
  obtain ⟨h1,above,long⟩ := mem_filter.mp h
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp h1
  have gt := cut.trans_lt above
  have room := H.has_room
  have small : n/p≤n/k := Nat.div_le_div_left gt.le (by omega : 0<k)
  exact ⟨prime.pos,small_remainder prime gt dv,
    mem_Icc.mpr ⟨Nat.div_pos (prime_location (by omega) prime dv) prime.pos,
      Nat.div_le_div_left above.le (by omega : 0<Q)⟩,
    long,(prime_cycle prime (prime.odd_of_ne_two (by omega))).2.2,
    Nat.mem_divisors.mpr ⟨H.forced prime gt dv, by omega⟩⟩

theorem one_quotient (H : Later k n b) (cut : k≤Q) (D : ℕ) (pj : 0<j) :
    ((late n k Q D).filter fun p => n/p=j).card ≤
      (n-b-j).divisors.card*(k/(D+1)/j+1) := by
  let t := (late n k Q D).filter fun p => n/p=j
  have maps : Set.MapsTo cycleAt (t : Set ℕ) ↑(n-b-j).divisors := by
    intro p hp
    obtain ⟨a,c⟩ := mem_filter.mp hp
    exact c ▸ (late_rules H cut a).2.2.2.2.2
  rw [card_eq_sum_card_fiberwise maps]
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro d _
  by_cases gt : D<d
  · apply capacity (n:=n) pj gt
    intro p hp
    obtain ⟨q,e⟩ := mem_filter.mp hp
    obtain ⟨z,w⟩ := mem_filter.mp q
    obtain ⟨pos,short,_,_,dv,_⟩ := late_rules H cut z
    exact ⟨pos,w,short,e ▸ dv⟩
  have emp : (t.filter fun p => cycleAt p=d)=∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨q,e⟩ := mem_filter.mp hp
    exact gt (e ▸ (late_rules H cut (mem_filter.mp q).1).2.2.2.1)
  rw [emp,card_empty];exact Nat.zero_le _

end Window.FactorGap
