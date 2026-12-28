import EndAt

/- Keep the rounded-off part in the equation. The low two discarded
   positions, together with one from the previous step, will determine
   the next two precision tests for this particular control. -/
namespace Surplus
open Stripes Stripes.Binary

def K : ℤ := 737319473986095
def errorAt (r : ℤ) := 1+K*r^2
def unit (k : ℕ) : ℤ := 2^(2^k+2:ℕ)
def kept (k : ℕ) : ℤ := stepRoot k
def raw (k : ℕ) : ℤ := kept k * (3+K*kept k*kept k) / 2
def discarded (k : ℕ) := raw k / unit (k+1)
def previous : ℕ → ℤ
  | 0 => 1
  | k+1 => discarded k
def pays (k e : ℕ) := correctAt (45045*stepRoot k) (2^k+e)

theorem next (k : ℕ) : kept (k+1)=raw k%unit (k+1) := by
  rw [kept,stepRoot,raw,K,unit,kept]
  push_cast
  rfl

theorem unit_pos (k : ℕ) : 0 < unit k := by unfold unit;positivity

theorem unit_even (k : ℕ) : 2 ∣ unit k := dvd_pow_self (2:ℤ) (show 2^k+2 ≠ (0:ℕ) from Nat.succ_ne_zero _)

theorem advance (k : ℕ) : unit k ^ 2 = 4*unit (k+1) := by
  unfold unit
  rw [← pow_mul,show (4:ℤ)=2^2 by decide,← pow_add,pow_succ 2 k]
  congr 1
  omega

private theorem odd_error {x s : ℤ} (eq : errorAt x=2*s) : Odd x := by
  rw [Int.odd_iff]
  by_contra no
  have even : 2 ∣ x := by omega
  obtain ⟨t,ht⟩ := even
  have v : errorAt x = 1+2*(K*(2*t^2)) := by rw [errorAt,ht];ring
  omega

theorem forward {k : ℕ} {A : ℤ} (h : errorAt (kept k)=2*unit k*A) :
    errorAt (raw k)=4*unit (k+1)*A^2*(3+errorAt (kept k)) := by
  have r : raw k = kept k * (1+unit k*A) := by
    unfold raw
    have eq : 3+K*kept k*kept k=2*(1+unit k*A) := by
      unfold errorAt at h;linear_combination h
    rw [eq,mul_left_comm,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)]
  rw [r,← advance]
  unfold errorAt at *
  linear_combination (norm := ring_nf) (1+2*unit k*A)*h

theorem local_step {k : ℕ} {A : ℤ} (h : errorAt (kept k)=2*unit k*A) :
    ∃ B : ℤ, errorAt (kept (k+1))=2*unit (k+1)*B ∧
      B%2 = discarded k%2 ∧ (4 ∣ B ↔ discarded k%4 = 2*(A%2)) := by
  let a := discarded k
  let x := kept (k+1)
  obtain ⟨w,hw⟩ := unit_even (k+1)
  have div4 : 4 ∣ unit (k+1) := pow_dvd_pow (2:ℤ) (Nat.le_add_left 2 (2^(k+1)))
  have we : 2 ∣ w := by omega
  let E := K*(x+w*a)
  let B := 2*A^2*(3+errorAt (kept k))-a*E
  have raw_val : raw k=x+unit (k+1)*a := by
    unfold a x discarded
    rw [next]
    exact (Int.emod_add_mul_ediv _ _).symm
  have eq : errorAt x=2*unit (k+1)*B := by
    have up := forward h
    rw [raw_val] at up
    unfold B E errorAt at *
    rw [hw] at *
    linear_combination up
  have ox : Odd x := odd_error (s:=unit (k+1)*B) (by rw [eq,mul_assoc])
  have e : Odd E := (by decide : Odd K).mul (ox.add_even ((even_iff_two_dvd.mpr we).mul_right a))
  have ev : 2 ∣ errorAt (kept k) := by rw [h];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ea : 2 ∣ A^2-A := by
    rcases Int.even_or_odd A with ⟨t,ht⟩|⟨t,ht⟩
    · exact ⟨2*t^2-t,by rw [ht];ring⟩
    · exact ⟨2*t^2+t,by rw [ht];ring⟩
  have mult : 4 ∣ B - E*(2*A-a) := by
    obtain ⟨s,hs⟩ := ev
    obtain ⟨t,ht⟩ := e
    obtain ⟨v,hv⟩ := ea
    refine ⟨v+A^2*(1+s)-A*t,?_⟩
    unfold B
    rw [hs,ht]
    linear_combination 2*hv
  have cancel : 4 ∣ E*(2*A-a) ↔ 4 ∣ 2*A-a :=
    Seven.cancel_odd (d:=2) (by rw [Int.odd_iff] at e;omega)
  have parity : 2 ∣ B+a := by
    obtain ⟨t,ht⟩ := e
    refine ⟨A^2*(3+errorAt (kept k))-a*t,?_⟩
    unfold B
    rw [ht]
    ring
  exact ⟨B,eq,by change B%2=a%2;omega,by change 4∣B ↔ a%4=2*(A%2);omega⟩

theorem carry (k : ℕ) : ∃ A : ℤ, errorAt (kept k)=2*unit k*A ∧
    A%2 = previous k%2 := by
  induction k with
  | zero => exact ⟨46082467124131,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨A,built,_⟩ := ih
    obtain ⟨B,eq,lo,_⟩ := local_step built
    exact ⟨B,eq,lo⟩

theorem depth {k : ℕ} {A : ℤ} (h : errorAt (kept k)=2*unit k*A) (e : ℕ) :
    pays k (3+e) ↔ (2:ℤ)^e ∣ A := by
  unfold pays correctAt
  rw [← Nat.dvd_iff_mod_eq_zero]
  have cast : ((squareForm (45045*stepRoot k):ℕ):ℤ) = 45045*errorAt (kept k) := by
    unfold squareForm errorAt kept K
    push_cast
    ring
  have step : (2:ℤ)^(2^k+(3+e):ℕ) = (2*unit k)*2^e := by
    unfold unit
    rw [show 2^k+(3+e) = 1+(2^k+2)+e by omega,pow_add,pow_add,pow_one]
  have ne : 2*unit k ≠ 0 := mul_ne_zero (by decide) (unit_pos k).ne'
  have link : ((2:ℤ)^(2^k+(3+e):ℕ) ∣ (squareForm (45045*stepRoot k):ℤ)) ↔ (2:ℤ)^e ∣ A := by
    rw [cast,Seven.cancel_odd (by decide : ¬(2:ℤ) ∣ 45045),step,h,mul_dvd_mul_iff_left ne]
  exact_mod_cast link

theorem three (k : ℕ) : pays k 3 := by
  obtain ⟨_,eq,_⟩ := carry k
  exact (depth eq 0).mpr (by rw [pow_zero];exact one_dvd _)

theorem four (k : ℕ) :
    pays (k+1) 4 ↔ discarded k%2=0 := by
  obtain ⟨_,eq,_⟩ := carry k
  obtain ⟨B,up,par,_⟩ := local_step eq
  rw [show 4=3+1 from rfl,depth up,pow_one]
  omega

theorem five (k : ℕ) :
    pays (k+1) 5 ↔ discarded k%4=2*(previous k%2) := by
  obtain ⟨_,eq,old⟩ := carry k
  obtain ⟨_,up,_,next⟩ := local_step eq
  rw [show 5=3+2 from rfl,depth up,← old]
  exact next

theorem final_bits : previous 22%2=0 ∧ discarded 22%4=2 := by
  decide +kernel

theorem through_guards : pays 23 4 ∧ ¬pays 23 5 := by
  have bits := final_bits
  exact ⟨(four 22).mpr (by omega),fun h => by have := (five 22).mp h;omega⟩

end Surplus
