import SquareSignal
namespace Window.Nineteen
open Window.Growing Window.K

def strip : ℕ → ℤ → ℕ × ℤ
  | 0, w => (0,w)
  | r+1,w =>
    if 19∣w then
      let z := strip r (w/19)
      (z.1+1,z.2)
    else (0,w)

def part (b : ℕ) := strip ((signal b).natAbs.log2+1) (signal b)

def TailOK (v : ℕ × ℤ) := v.1%2=0 ∧ digit v.2 ∈ bright

instance (v : ℕ × ℤ) : Decidable (TailOK v) := by unfold TailOK;infer_instance

/-- First impossible depth, or none if every finite precision can be matched. -/
def stop (b : ℕ) : Option ℕ :=
  if b%18=17 then some 1
  else if b%18=5 ∧ ¬TailOK (part b) then some ((part b).1+1)
  else none

theorem strip_ok (r : ℕ) (w : ℤ) (nonzero : w ≠ 0) (small : w.natAbs<2^r) :
    w=19^(strip r w).1*(strip r w).2 ∧ ¬19∣(strip r w).2 := by
  induction r generalizing w with
  | zero => simp only [pow_zero] at small;omega
  | succ r ih =>
    rw [strip]
    split
    · next dv =>
      have eq := Int.mul_ediv_cancel' dv
      have m := congrArg Int.natAbs eq
      rw [Int.natAbs_mul,show (19:ℤ).natAbs=19 by decide] at m
      rw [pow_succ] at small
      obtain ⟨u,done⟩ := ih (w/19) (by omega) (by omega)
      exact ⟨by simp only [pow_succ',mul_assoc,←u,eq],done⟩
    · next h => exact ⟨by simp,h⟩

theorem parts (b : ℕ) :
    signal b=19^(part b).1*(part b).2 ∧ ¬19∣(part b).2 :=
  strip_ok _ _ (signal_ne _) Nat.lt_log2_self

theorem value_test (b d : ℕ) :
    square d (signal b) ↔ d≤(part b).1 ∨ TailOK (part b) := by
  let k := (part b).1
  let z := (part b).2
  have e : signal b=19^k*z := (parts _).1
  have first : ¬(19:ℤ)∣z := (parts _).2
  by_cases h : d≤k
  · refine iff_of_true ⟨0,?_⟩ (Or.inl h)
    rw [e]
    have dv := dvd_mul_of_dvd_left (pow_dvd_pow (19:ℤ) h) z
    rw [show (0:ℤ)^2=0 by decide]
    exact (Int.modEq_zero_iff_dvd.mpr dv).symm
  · have cut : ¬(19:ℤ)^(k+1)∣19^k*z := by
      rw [pow_succ]
      exact fun f => first ((mul_dvd_mul_iff_left (by positivity : (19:ℤ)^k≠0)).mp f)
    rw [e,settled_square (show k+1≤d by omega) cut (Int.ModEq.refl _),
        last_digit,or_iff_right first,or_iff_right h]
    rfl

theorem accepts_iff (b d : ℕ) :
    Attainable 16 (19^(d+1)) b ↔
      b%18≠17 ∧ (b%18=5 → d+1≤(part b).1 ∨ TailOK (part b)) := by
  rw [every_depth,value_test]

theorem reading (b d : ℕ) :
    Attainable 16 (19^d) b ↔ ∀ j, stop b=some j → d<j := by
  cases d with
  | zero =>
    refine iff_of_true ⟨0,by simp [Nat.ModEq,Nat.mod_one]⟩ ?_
    intro j e
    unfold stop at e
    split_ifs at e <;> simp_all <;> omega
  | succ d =>
    rw [accepts_iff,stop]
    by_cases h : b%18=17
    · simp [h]
    by_cases s : b%18=5
    · by_cases a : TailOK (part b)
      · simp [s,a]
      · simp [s,a]
    · simp [h,s]

theorem all_digits (b : ℕ) :
    stop b=none ↔ ∀ d : ℕ, Attainable 16 (19^d) b := by
  constructor
  · intro h d
    rw [reading,h]
    simp
  · intro g
    cases h : stop b with
    | none => rfl
    | some j => exact ((Nat.lt_irrefl j) ((reading _ _).mp (g j) _ h)).elim

theorem first_miss {b j : ℕ} (h : stop b=some j) :
    (∀ d<j, Attainable 16 (19^d) b) ∧ ∀ d≥j, ¬Attainable 16 (19^d) b := by
  constructor
  · intro d low
    rw [reading,h]
    simpa using low
  · intro d hi g
    exact hi.not_gt ((reading _ _).mp g _ h)

theorem must_pass {b n : ℕ} (hit : ways n 16=2^b) : stop b=none :=
  (all_digits b).mpr fun _ => ⟨n,by rw [hit]⟩

end Window.Nineteen
