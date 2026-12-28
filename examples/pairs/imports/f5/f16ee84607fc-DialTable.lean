import TotalCopies

/- A finite table of 45 possible quotients and 90 possible exponents.
   All nine tests have to use the same exponent. -/
namespace Tenth

def moduli : List ℕ := [9,25,11,61,73,7,109,13,151]
def budget : ℕ := 16507174258575
def base (l u : ℕ) := 201601*u^2 + 678226*l*u + 6735
def agrees (D n u j : ℕ) : Prop := base (2^n) u ≡ (2^n)^2*j [MOD D]

def squareTest (j e d : ℕ) : Bool :=
  let target := ((114997626769+201601*j)*4^e)%d
  (List.range d).any fun v => (v*v+1357782735)%d == target

def passesAll (j e : ℕ) : Bool := moduli.all (squareTest j e)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem empty :
    (List.range 45).all (fun h =>
     (List.range 90).all (fun e => !(passesAll (79+1024*h) e))) = true := by
  decide +kernel

theorem common : moduli.all (fun d =>
    decide (0<d) && (budget%d == 0) && ((4^90:ℕ)%d == 1%d)) = true := by
  decide

theorem sound {n u j : ℕ} (ok : agrees budget n u j) :
    passesAll j (n%90) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have rules := List.all_eq_true.mp common d hd
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at rules
  have same : (4:ℕ)^(n%90) ≡ 4^n [MOD d] := by
    have per : (4:ℕ)^90 ≡ 1 [MOD d] := rules.2
    have later := (Nat.ModEq.refl (4^(n%90))).mul (per.pow (n/90))
    rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at later
    exact later.symm
  have rise : (2^n:ℕ)^2 = 4^n := by rw [← pow_mul,mul_comm,pow_mul];rfl
  have base_eq : base (2^n) u ≡ (2^n)^2*j [MOD d] :=
    Nat.ModEq.of_dvd (Nat.dvd_of_mod_eq_zero rules.1.2) ok
  let x := 201601*u+339113*2^n
  have calc1 : x*x+1357782735 = 201601*base (2^n) u + 114997626769*(2^n)^2 := by
    unfold x base;ring
  have calc2 : x*x+1357782735 ≡ (114997626769+201601*j)*4^n [MOD d] := by
    rw [calc1,← rise,show (114997626769+201601*j)*(2^n)^2 =
        201601*((2^n)^2*j)+114997626769*(2^n)^2 by ring]
    exact (base_eq.mul_left _).add_right _
  apply List.any_eq_true.mpr
  refine ⟨x%d,List.mem_range.mpr (Nat.mod_lt _ rules.1.1),?_⟩
  rw [beq_iff_eq]
  have low := Nat.mod_modEq x d
  exact (((low.mul low).add_right 1357782735).trans calc2).trans (same.symm.mul_left _)

theorem ten {n u j : ℕ} (small : j ≤ 46111) (last : j%1024 = 79) :
    ¬ agrees budget n u j := by
  intro ok
  have h : j/1024 < 45 := by omega
  have closed := List.all_eq_true.mp empty _ (List.mem_range.mpr h)
  have done := List.all_eq_true.mp closed (n%90) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [show 79+1024*(j/1024)=j by omega,sound ok] at done
  exact Bool.false_ne_true done

end Tenth
