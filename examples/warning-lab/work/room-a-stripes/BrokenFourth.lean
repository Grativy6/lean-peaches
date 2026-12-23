import JetProof

noncomputable section
namespace Stripes.Frequency
open Polynomial Stripes.Tree

/-- At depth 70, powers through four are needed. A four-coefficient
    layer test alone would miss the last required divisibility check. -/
def five (k n h : ℕ) (linearBit : Bool) : Bool :=
  let l := (jet k 138 70 4 n).1
  (List.range 5).all fun i =>
    l[i]?.getD 0 % (2:ℤ)^(h+1) ==
      if i=0 ∨ (i=1 ∧ linearBit) ∨ i=2 then (2:ℤ)^h else 0

def gate (b : Bool) : ℤ[X] := if b then 1+X+X^2 else 1+X^2

theorem gate_degree (b : Bool) : ((gate b).map red).natDegree=2 := by
  cases b <;> simp only [gate,Bool.false_eq_true,ite_false,ite_true,Polynomial.map_add,
    Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X]
  · rw [natDegree_add_eq_right_of_natDegree_lt (by simp),natDegree_X_pow]
  · rw [natDegree_add_eq_right_of_natDegree_lt (by simp),natDegree_X_pow]

theorem gate_coeff (b : Bool) (i h : ℕ) :
    (gate b).coeff i * 2^h = if i=0 ∨ (i=1 ∧ b) ∨ i=2 then (2:ℤ)^h else 0 := by
  cases b <;> simp only [gate,Bool.false_eq_true,ite_false,ite_true,
    coeff_add,coeff_one,coeff_X,coeff_X_pow] <;> split_ifs <;> simp_all

theorem tested_five {k n h : ℕ} {b : Bool} (bound : h<350) (test : five k n h b) :
    Layer (onDisk 138 70 (segment k n)) h 2 := by
  have layer : Exhibits (onDisk 138 70 (segment k n)) h (gate b) := by
    apply from_coeff
    intro i
    rw [gate_coeff]
    by_cases low : i<5
    · simp only [five,List.all_eq_true,List.mem_range,beq_iff_eq] at test
      have x := test i low
      rw [(jet_correct k 138 70 4 n).1 i (by omega)] at x
      exact x
    have high : (2:ℤ)^(h+1) ∣ (onDisk 138 70 (segment k n)).coeff i := by
      rw [onDisk_coeff,← pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    rw [Int.emod_eq_zero_of_dvd high,ite_eq_right (by omega)]
  have deg := gate_degree b
  exact deg ▸ from_digit layer (fun bad => by rw [bad,natDegree_zero] at deg;contradiction)

def checked70 (start e n v x y : ℕ) (b : Bool) :=
  decide (n ≤ start ∧ v < 350) && five start n v b &&
  small start 138 71 n x 1 0 0 0 &&
  small start (138+2^70) 71 n y 1 0 0 0 &&
  preserves e 138 70 n v && preserves e 138 71 n x && preserves e (138+2^70) 71 n y

theorem apply70 {start e n v x y k : ℕ} {b : Bool} (ok : checked70 start e n v x y b)
    (low : k % 2^e = start) : SplitAt (segment k k) 138 70 2 := by
  simp only [checked70,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨le,bound⟩,p⟩,l⟩,r⟩,pp⟩,ll⟩,rr⟩ := ok
  have eq : 2^e*(k/2^e)+start=k := by rw [←low,Nat.div_add_mod]
  have dv : 2^e ∣ 2^e*(k/2^e) := dvd_mul_right _ _
  obtain ⟨hp,P⟩ := transfer dv (tested_five bound p) pp
  obtain ⟨hl,L⟩ := transfer dv (unit_layer (unit_digit l)) ll
  obtain ⟨hr,R⟩ := transfer dv (unit_layer (unit_digit r)) rr
  rw [eq] at hp P hl L hr R
  apply persists hp hl hr _ (by omega)
  rw [SplitAt,P,L,R]

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem branch75 : checked70 26589047229808068520014 75 143 280 280 280 true :=
  by decide +kernel
theorem branch76 : checked70 45478513161286649374798 76 144 281 281 282 false :=
  by decide +kernel

theorem extra70 {k : ℕ} (hit : k%2^75=26589047229808068520014 ∨
    k%2^76=45478513161286649374798) : SplitAt (segment k k) 138 70 2 :=
  hit.elim (apply70 branch75) (apply70 branch76)

end Stripes.Frequency
