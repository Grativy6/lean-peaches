import ExactSplit

noncomputable section
namespace Stripes
open Polynomial

def linearTest (b a d n h : ℕ) :=
  small b a d n h 0 1 0 0 || small b a d n h 1 1 0 0

theorem linear_layer {b a d n h : ℕ} (test : linearTest b a d n h) :
    Layer (onDisk a d (segment b n)) h 1 := by
  simp only [linearTest,Bool.or_eq_true] at test
  rcases test with t|t
  · have eq := recognized t (R:=X) (by norm_num [first,coeff_X]) (by simp)
    simpa using from_digit eq (by simp)
  · have eq := recognized t (R:=1+X) (by norm_num [first,coeff_X,coeff_one]) (by simp)
    have deg : (((1+X:ℤ[X]).map red)).natDegree=1 := by simp
    exact deg ▸ from_digit eq (fun bad => by rw [bad,natDegree_zero] at deg; contradiction)

/-- Check the degree at the cutoff, and enough digits for that answer
    to survive changes in k and to continue appending terms. -/
def observe (b e a d n h m : ℕ) : Bool :=
  preserves e a d n h && match m with
  | 0 => small b a d n h 1 0 0 0
  | 1 => linearTest b a d n h
  | 2 => quadratic b a d n h
  | _ => false

theorem observed {b e a d n h m k : ℕ} (test : observe b e a d n h m)
    (rem : k % 2^e = b) :
    Ready k a d n ∧ degree2 (onDisk a d (segment k n)) = m := by
  simp only [observe,Bool.and_eq_true] at test
  have lay : Layer (onDisk a d (segment b n)) h m := by
    match m with
    | 0 => exact unit_layer (unit_digit test.2)
    | 1 => exact linear_layer test.2
    | 2 => exact quadratic_layer test.2
    | n+3 => simp at test
  have eq : 2^e*(k/2^e)+b=k := by rw [←rem,Nat.div_add_mod]
  have dv : 2^e ∣ 2^e*(k/2^e) := dvd_mul_right _ _
  have z := transfer dv lay test.1
  rwa [eq] at z

abbrev Triple := ℕ × ℕ × ℕ

def traceAt (k a d n : ℕ) : Triple :=
  (degree2 (onDisk a d (segment k n)),
   degree2 (onDisk a (d+1) (segment k n)),
   degree2 (onDisk (a+2^d) (d+1) (segment k n)))

def checkTrace (b e a d n : ℕ) (orders shape : Triple) : Bool :=
  observe b e a d n orders.1 shape.1 &&
  observe b e a (d+1) n orders.2.1 shape.2.1 &&
  observe b e (a+2^d) (d+1) n orders.2.2 shape.2.2

def dropOf (x : Triple) := x.1 - (x.2.1+x.2.2)

theorem trace_law {b e a d n k : ℕ} {orders shape : Triple} (low : a < 2^d)
    (test : checkTrace b e a d n orders shape) (rem : k % 2^e = b) :
    traceAt k a d n = shape ∧ loss (segment k k) a d = dropOf shape := by
  simp only [checkTrace,Bool.and_eq_true] at test
  obtain ⟨p,P⟩ := observed test.1.1 rem
  obtain ⟨l,L⟩ := observed test.1.2 rem
  obtain ⟨r,R⟩ := observed test.2 rem
  constructor
  · rw [traceAt,P,L,R]
  · rw [exact_loss low p l r, loss,P,L,R]
    rfl

/-- Each pair is a representative and the number of bits needed. -/
def seeds : List (ℕ × ℕ) :=
  [(0,2),(1,2),(2,3),(7,3),(3,4),(6,4),(11,5),(30,5),
   (27,6),(46,6),(14,7),(123,7),(59,8),(78,8),(187,8),(206,8)]

def signatureAt (e : ℕ) : Triple :=
  if e ≤ 5 then (1,1,0) else if e = 8 then (2,0,2) else (2,0,0)

def testsAt (t : ℕ × ℕ) : Bool :=
  let e := t.2
  let orders := (min (13+e) 19,min (14+e) 19,13+e)
  decide (e ≤ 8) && checkTrace t.1 e 10 7 13 orders (signatureAt e)

def patternAt (k : ℕ) : Triple :=
  if k%32=14 ∨ k%32=27 then
    if k%128=59 ∨ k%128=78 then (2,0,2) else (2,0,0)
  else (1,1,0)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem first_tests : seeds.all testsAt := by decide +kernel

theorem first_cover : ∀ k : Fin 256, seeds.any (fun t =>
    (k.val%2^t.2 == t.1) && decide (signatureAt t.2 = patternAt k.val)) = true := by
  decide +kernel

/-- Exact behavior of the principal split at every allowance k,
    including k below the common cutoff. -/
theorem first_trace (k : ℕ) :
    traceAt k 10 7 13 = patternAt k ∧
    loss (segment k k) 10 7 = dropOf (patternAt k) := by
  obtain ⟨t,mem,h⟩ := List.any_eq_true.mp (first_cover ⟨k%256,Nat.mod_lt _ (by decide)⟩)
  have val := List.all_eq_true.mp first_tests t mem
  simp only [testsAt,Bool.and_eq_true,decide_eq_true_eq] at val
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have dv : 2^t.2 ∣ 256 := pow_dvd_pow 2 (show t.2 ≤ 8 from val.1)
  have eq : patternAt (k%256) = patternAt k := by
    rw [patternAt,patternAt,Nat.mod_mod_of_dvd k (by decide : 32 ∣ 256),
        Nat.mod_mod_of_dvd k (by decide : 128 ∣ 256)]
  rw [Nat.mod_mod_of_dvd k dv,eq] at h
  rw [← h.2]
  exact trace_law (by decide) val.2 h.1

end Stripes
