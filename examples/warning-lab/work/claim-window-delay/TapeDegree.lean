import Tape
namespace Window.Delay
open Polynomial Stripes Window.Block Window.Narrow

def divisor : Tape → ℕ
  | [] => 0
  | x :: xs => Nat.gcd x.natAbs (divisor xs)

def height (xs : Tape) := (divisor xs).trailingZeros

def lastDigit (xs : Tape) (v : ℕ) :=
  let s : ℤ := 2^(v+1)
  Nat.findGreatest (fun j => ¬s ∣ atIndex xs j) xs.length

def measure (xs : Tape) := lastDigit xs (height xs)
def weight (k d r : ℕ) := measure (tape k d r)

theorem divisor_rule (xs : Tape) (b : ℕ) :
    2^b ∣ divisor xs ↔ ∀ i, (2:ℤ)^b ∣ atIndex xs i := by
  induction xs with
  | nil => simp [divisor,atIndex]
  | cons x xs ih =>
    have eq : 2^b ∣ x.natAbs ↔ (2:ℤ)^b ∣ x := by
      rw [←Int.natAbs_dvd_natAbs, Int.natAbs_pow]
      rfl
    rw [divisor,Nat.dvd_gcd_iff,ih,eq]
    constructor
    · rintro ⟨dx,ds⟩ (_|i)
      · exact dx
      · exact ds i
    · exact fun h => ⟨h 0, fun i => h (i+1)⟩

theorem content {xs : Tape} {P : ℤ[X]} (rep : Represents xs P) (b : ℕ) :
    2^b ∣ divisor xs ↔ C ((2:ℤ)^b) ∣ P := by
  rw [divisor_rule,C_dvd_iff_dvd_coeff]
  exact forall_congr' fun i => by rw [rep i]

theorem right_height {xs : Tape} {P : ℤ[X]} {v e : ℕ}
    (rep : Represents xs P) (q : Layer P v e) : height xs=v := by
  have p : 0<divisor xs := Nat.pos_of_ne_zero (by
    intro zero
    have := q.order ((content rep (v+1)).mp (by rw [zero];exact dvd_zero _))
    omega)
  have h := true_depth p
  apply le_antisymm (q.order ((content rep _).mp h.1))
  exact le_of_not_gt fun lt => h.2 (dvd_trans (Nat.pow_dvd_pow _ lt)
    ((content rep _).mpr q.divides))

theorem last_test {xs : Tape} {P : ℤ[X]} {v e : ℕ}
    (rep : Represents xs P) (q : Layer P v e) :
    ¬(2:ℤ)^(v+1) ∣ atIndex xs e ∧
    ∀ j, ¬(2:ℤ)^(v+1) ∣ atIndex xs j → j≤e := by
  obtain ⟨g,eq,nz,degree⟩ := q
  have testiff (i : ℕ) : (2:ℤ)^(v+1) ∣ atIndex xs i ↔ (g.map red).coeff i=0 := by
    rw [rep,eq,coeff_C_mul,pow_succ,Int.mul_dvd_mul_iff_left (by simp : (2:ℤ)^v ≠ 0),
      coeff_map,red_zero]
  rw [testiff,←degree,coeff_natDegree]
  refine ⟨leadingCoeff_ne_zero.mpr nz,?_⟩
  intro j bad
  rw [testiff] at bad
  exact le_of_not_gt fun lt => bad (coeff_eq_zero_of_natDegree_lt lt)

theorem last_correct {xs : Tape} {P : ℤ[X]} {v e : ℕ}
    (rep : Represents xs P) (q : Layer P v e) : lastDigit xs v=e := by
  obtain ⟨ne,maximal⟩ := last_test rep q
  have le : e≤xs.length := le_of_not_gt (by
    intro lt
    apply ne
    rw [atIndex,List.getElem?_eq_none lt.le]
    exact dvd_zero _)
  unfold lastDigit
  exact le_antisymm (maximal _ (Nat.findGreatest_spec (P:=fun j => ¬(2:ℤ)^(v+1) ∣ atIndex xs j) le ne)) (Nat.le_findGreatest le ne)

theorem measure_ok {xs : Tape} {P : ℤ[X]} (rep : Represents xs P) (nz : P≠0) :
    measure xs=degree2 P := by
  obtain ⟨v,h⟩ := degree2_spec nz
  rw [measure,right_height rep h,last_correct rep h]

theorem disk_nonzero (k d r : ℕ) : disk k d r≠0 := by
  intro e
  have h := disk_start k d r
  rw [e,eval_zero] at h
  exact (mul_ne_zero (by positivity : (k.factorial:ℤ)≠0)
    (by exact_mod_cast (Window.K.positive r k).ne' : (Window.K.ways r k:ℤ)≠0)) h.symm

theorem weight_eq (k d r : ℕ) : weight k d r=room k d r :=
  measure_ok (tape_ok _ _ _) (disk_nonzero _ _ _)

end Window.Delay
