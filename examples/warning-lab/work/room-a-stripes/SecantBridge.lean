import SecantCost

noncomputable section
namespace Stripes.Slide
open Polynomial Finset Density

variable {J b m z n h w R l a e i t : ℕ} {q c r : ℤ}
  {s : Finset ℕ} {f : ℕ → ℕ}

def expanded (J b m z : ℕ) (q c r : ℤ) :=
  (test J b (m-z) q c r).comp (C ((2:ℤ)^z)*X)

theorem at_input (le : z ≤ m) (sample : q*a=c+(r*2^z)*t) :
    (expanded J b m z q c r).eval (t:ℤ) =
      (J.factorial:ℤ)*q^J*(segment (b+2^m*t) J).eval (a:ℤ) := by
  rw [expanded,eval_comp,eval_mul,eval_C,eval_X]
  apply test_at
  · push_cast
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel le]
  · rwa [← mul_assoc]

theorem at_zero (J b m z : ℕ) (q c r : ℤ) :
    (expanded J b m z q c r).eval 0 = J.factorial*initial J b q c := by
  simp [expanded,eval_comp,test_zero]

def Reads (J b m H : ℕ) (f : ℕ → ℕ) (s : Finset ℕ) :=
  ∀ t ∈ s, (2:ℤ)^(vf J+H) ∣ (segment (b+2^m*t) J).eval (f t:ℤ)

/-- Matching samples on one short rational line give a high value
    of the original segment, evaluated homogeneously at c/q. -/
theorem transfer_back {H : ℕ} (le : z ≤ m) (size : n ≤ s.card)
    (low : ∀ x ∈ s, x ≤ 2^l) (point : i ∈ s)
    (above : J < f i) (safe : Clear (f i) J e)
    (line : Line s f R l (e+z) q r c)
    (data : Reads J b m H f s) (enough : z*n+n*l ≤ H) :
    (2:ℤ)^((vf J-e)+z*n) ∣ initial J b q c := by
  obtain ⟨v,eq⟩ := line.steep
  let u := (2:ℤ)^e*v
  have slope : r = u*2^z := by rw [eq,pow_add];unfold u;ring
  have on (t : ℕ) (mem : t ∈ s) : q*f t=c+(u*2^z)*t := by
    rw [← slope]
    exact line.on_line t mem
  have early := test_content (b:=b) (m:=m-z) above safe
    (show q*f i=c+u*↑(2^z*i:ℕ) by rw [on i point];push_cast;ring)
    (show (2:ℤ)^e ∣ u from dvd_mul_right _ _)
  have whole (j : ℕ) (hj : n ≤ j) :=
    scaled_tail early z hj
  have values (t : ℕ) (mem : t ∈ s) :
      (2:ℤ)^(vf J+(vf J-e)+z*n+n*l) ∣ (expanded J b m z q c u).eval (t:ℤ) := by
    rw [at_input le (on t mem)]
    apply dvd_trans (pow_dvd_pow _ (show vf J+(vf J-e)+z*n+n*l ≤ vf J+(vf J+H) by omega))
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (factorial_order _).lower _) (data _ mem)
  have high := extrapolate_zero size low whole values
  change (2:ℤ)^(vf J+(vf J-e)+z*n) ∣ (expanded J b m z q c u).eval 0 at high
  rw [at_zero,add_assoc] at high
  exact (factorial_order J).cancel_lower high

end Stripes.Slide
