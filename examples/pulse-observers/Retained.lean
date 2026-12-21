import Battery

noncomputable section
namespace Retained
open Battery Skip Payout ProbeTree PublicAnswer

/-- Credit visible just before the final read. Private diversions are
   kept outside both public telemetry fields, even after that read. -/
def charge : ℝ := 0.625084
def funded (keep : Mask → ℝ) :=
  ∀ m, charge ≤ keep m ∧ keep m ≤ budget m
def released (keep : Mask → ℝ) (m : Mask) (j : Bool) :=
  (answer m j,charge,keep m-charge)
def anonymous (keep : Mask → ℝ) :=
  ∀ j, hidesSkipped (fun m => released keep m j)

theorem enough : charge < base := by
  unfold charge base
  linarith [Five.bank_floor normal]

theorem fee_price (x : ℝ) : fees held x = charge := constant_bill x

theorem equivalent (keep : Mask → ℝ) :
    anonymous keep ↔ hidesSkipped keep := by
  constructor
  · intro p i j hi hj
    have h := congrArg (fun z => z.2.2) (p true i j hi hj)
    simpa [released] using h
  · intro p j i k hi hk
    simp only [released,when_off hi,when_off hk,p i k hi hk]

def ceiling (m : Mask) := if m.no15 || m.no16 then base+a else base

theorem skipped {m : Mask} (s : m ≠ normal) : ceiling m = base+a := by
  rcases m with ⟨l,r⟩
  cases l <;> cases r <;> simp [normal,ceiling] at *

theorem best : funded ceiling ∧ anonymous ceiling := by
  constructor
  · intro m
    by_cases s : m = normal
    · subst m
      exact ⟨enough.le,le_rfl⟩
    · rw [skipped s]
      exact ⟨by linarith [positive.1,enough],not_zero s⟩
  · rw [equivalent]
    exact fun _ _ i j => (skipped i).trans (skipped j).symm

theorem upper {k : Mask → ℝ} (p : funded k) (q : anonymous k) (m : Mask) :
    k m ≤ ceiling m := by
  by_cases n : m = normal
  · subst m; exact (p normal).2
  · rw [skipped n,(equivalent _).mp q _ _ n off15]
    have f := (p only15).2
    rw [law] at f
    simpa [amount,only15] using f

def reserve (k : Mask → ℝ) (m : Mask) := budget m - k m

theorem least_reserve {k : Mask → ℝ} (p : funded k) (q : anonymous k)
    (m : Mask) : reserve ceiling m ≤ reserve k m :=
  sub_le_sub_left (upper p q m) _

theorem costs :
    reserve ceiling normal = 0 ∧ reserve ceiling only15 = 0 ∧
    reserve ceiling only16 = b-a ∧ reserve ceiling Skip.both = b := by
  simp [reserve,ceiling,normal,only15,only16,Skip.both,law,amount]

/-- An observer with access to the diversion too gets the original
    pre-read credit back exactly. -/
theorem outside (k : Mask → ℝ) (m : Mask) :
    recover (charge + (k m-charge) + reserve k m) = m := by
  rw [reserve,show charge+(k m-charge)+(budget m-k m)=budget m by ring,recover_exact]

/-- A sum of two private local contributions without any context from
    the other event. Constants and different leakage weights can be
    absorbed into the two functions. -/
def separate (k : Mask → ℝ) :=
  ∃ f g : Bool → ℝ, ∀ m, k m = f m.no15 + g m.no16

theorem rectangle (k : Mask → ℝ) :
    separate k ↔ k normal + k Skip.both = k only15 + k only16 := by
  constructor
  · rintro ⟨f,g,h⟩
    rw [h,h,h,h]
    simp only [normal,only15,only16,Skip.both]
    ring
  · intro h
    refine ⟨fun a => k ⟨a,false⟩,fun b => k ⟨false,b⟩-k normal,?_⟩
    rintro ⟨i,j⟩
    unfold normal only15 only16 Skip.both at *
    cases i <;> cases j <;> linarith

theorem forgotten {k : Mask → ℝ} (s : separate k) (p : anonymous k) (m : Mask) :
    k m = k normal := by
  have x := (rectangle _).mp s
  have y := (equivalent _).mp p
  by_cases n : m = normal
  · rw [n]
  rw [y m only15 n off15]
  linarith [y Skip.both only15 offBoth off15,y only16 only15 off16 off15]

theorem separate_ceiling {k : Mask → ℝ} (s : separate k) (p : anonymous k)
    (q : funded k) (m : Mask) : k m ≤ base := by
  rw [forgotten s p]
  exact (q normal).2

theorem no_context :
    separate (fun _ => base) ∧ funded (fun _ => base) ∧ anonymous (fun _ => base) := by
  rw [rectangle,equivalent]
  exact ⟨rfl,fun m => ⟨enough.le,smallest m⟩,fun _ _ _ _ => rfl⟩

theorem advantage {m : Mask} (p : m ≠ normal) : ceiling m - base = a := by
  rw [skipped p]
  ring

end Retained
