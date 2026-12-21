import Edges

/- Charge the motion to guaranteed units on that pulse. Only its unspent
   part enters the next gap. Nothing is drawn from the fractional level. -/
noncomputable section
namespace Reset
open Bucket Drain Leaky Travel Edges ExamplePrice

/-- false charges real releases. true charges every pulse including dry ones. -/
def due (always : Bool) (i : ℕ) := always || stroke i

theorem actual_bill {t : ℕ → ℝ} (p : permitted t) {f : ℝ} (hf : source f)
    {i : ℕ} (hi : i < 17) (always : Bool) :
    due always i = true ↔ always = true ∨ 0 < release 25 (t i) (input 25 f t i) := by
  rw [moved p hi hf,due,Bool.or_eq_true]

def charged (always : Bool) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  if due always i then z i else 0

def afterOpen (always : Bool) (w : ℝ) (o : ℕ → ℝ) (i : ℕ) :=
  68 - w - charged always o i

def saved (always : Bool) (w : ℝ) (o c : ℕ → ℝ) (i : ℕ) :=
  afterOpen always w o i - charged always c i

def credits (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => speed * (credits z n + z n * unitPrice)

def Safe (always : Bool) (w : ℝ) (o c : ℕ → ℝ) :=
  ∀ i, i < 17 → 0 ≤ afterOpen always w o i ∧ 0 ≤ saved always w o c i

def Paid (always : Bool) (w : ℝ) (o c : ℕ → ℝ) (E : ℝ) :=
  Safe always w o c ∧ E ≤ credits (saved always w o c) 16

theorem balanced (always : Bool) (w : ℝ) (o c : ℕ → ℝ) (i : ℕ)
    {t : ℕ → ℝ} (ht : permitted t) {f : ℝ} (hf : source f) :
    states 25 f t (i+1) + release 25 (t i) (input 25 f t i) +
      charged always o i + charged always c i + w + saved always w o c i =
    input 25 f t i + 68 := by
  have p : 0 ≤ f := by rcases hf with rfl|rfl <;> linarith [params.1,params.2.2.1]
  have h := (honest (g:=25) (h:=1000) (by norm_num [lawful,Tubes.S]) ht p i).2.2.2
  norm_num only [Nat.cast_ofNat] at h
  rw [h,saved,afterOpen]
  ring

theorem flat (w : ℝ) (n : ℕ) : credits (fun _ => w) n = bank speed w n := by
  induction n with
  | zero => simp [credits,bank,Power.series]
  | succ n ih => rw [credits,ih,bank_step]

theorem multiply (z : ℕ → ℝ) (k : ℝ) (n : ℕ) :
    credits (fun i => k * z i) n = k * credits z n := by
  induction n with
  | zero => simp [credits]
  | succ n ih => rw [credits,ih,credits]; ring

theorem net (always : Bool) (w : ℝ) (o c : ℕ → ℝ) (n : ℕ) :
    credits (saved always w o c) n =
      bank speed (68-w) n - credits (charged always o) n - credits (charged always c) n := by
  induction n with
  | zero => simp [credits,bank,Power.series]
  | succ n ih =>
    rw [credits,ih,bank_step,credits,credits]
    unfold saved afterOpen
    ring

/-- Exact test for nonnegative prices even if they vary pulse by pulse.
    The local check includes the closing on pulse 17. The meter has
    only credits from pulses 1 through 16. -/
theorem variable_iff (always : Bool) (w E : ℝ) (o c : ℕ → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    Paid always w o c E ↔
      (∀ i, i < 17 → w + charged always o i + charged always c i ≤ 68) ∧
      E + credits (charged always o) 16 + credits (charged always c) 16 ≤
        bank speed (68-w) 16 := by
  rw [Paid,net]
  constructor
  · rintro ⟨localOK,price⟩
    refine ⟨fun i hi => ?_,by linarith⟩
    have h := (localOK i hi).2
    unfold saved afterOpen at h
    linarith
  · rintro ⟨localOK,price⟩
    refine ⟨fun i hi => ?_,by linarith⟩
    have nonneg : 0 ≤ charged always c i := by unfold charged; split <;> simp [hc]
    unfold saved afterOpen
    constructor <;> linarith [localOK i hi]

def weight (always : Bool) := credits (charged always (fun _ => 1)) 16

theorem weight_pos (always : Bool) : 0 < weight always := by
  have step : 0 < speed := by norm_num [speed,Tubes.rate,Tubes.S,Cross.splitRate]
  have price : 0 < unitPrice := by linarith [currency.1]
  have ge (n : ℕ) : 0 ≤ credits (charged always (fun _ => 1)) n := by
    induction n with
    | zero => simp [credits]
    | succ n ih =>
      rw [credits]
      exact mul_nonneg step.le (add_nonneg ih (mul_nonneg (by unfold charged; split <;> norm_num) price.le))
  have one : charged always (fun _ => 1) 15 = 1 := by cases always <;> norm_num [charged,due,stroke,plan]
  rw [weight,credits,one,one_mul]
  exact mul_pos step (add_pos_of_nonneg_of_pos (ge 15) price)

theorem cost_flat (always : Bool) (k : ℝ) :
    credits (charged always (fun _ => k)) 16 = k * weight always := by
  unfold weight
  rw [← multiply]
  congr 1
  funext i
  unfold charged
  split <;> simp

def fixed (always : Bool) (w o c E : ℝ) :=
  Paid always w (fun _ => o) (fun _ => c) E

def limit (always : Bool) (w E : ℝ) :=
  min (68-w) ((bank speed (68-w) 16 - E) / weight always)

/-- Fixed nonnegative opening and closing prices share one exact cap.
    Equality counts. The 17th cycle is charged from the current supply. -/
theorem fixed_iff (always : Bool) {w o c E : ℝ}
    (ho : 0 ≤ o) (hc : 0 ≤ c) :
    fixed always w o c E ↔ o + c ≤ limit always w E := by
  rw [fixed,variable_iff always w E _ _ (fun _ => hc),cost_flat,cost_flat,
    limit,le_min_iff,le_div_iff₀ (weight_pos always)]
  constructor
  · rintro ⟨localOK,bill⟩
    have last := localOK 16 (by decide)
    have due17 : due always 16 = true := by cases always <;> decide
    simp only [charged,due17,ite_true] at last
    constructor <;> linarith
  · rintro ⟨u,v⟩
    refine ⟨fun i _ => ?_,by linarith⟩
    unfold charged
    split <;> linarith

theorem old_read (always : Bool) {w o c : ℝ} (ho : 0 ≤ o) (hc : 0 ≤ c) :
    (fixed always w o c 0.63 ∧ guaranteed 0.63 oldMark) ↔
    o+c ≤ limit always w 0.63 := by
  rw [fixed_iff always ho hc]
  exact ⟨And.left,fun h => ⟨h,old_works⟩⟩

theorem same_mark (always : Bool) {w o c : ℝ} (ho : 0 ≤ o) (hc : 0 ≤ c) :
    (∃ E, 0 ≤ E ∧ fixed always w o c E ∧ guaranteed E oldMark) ↔
    o+c ≤ limit always w fixedBill := by
  rw [← fixed_iff always ho hc]
  have cost : 0 ≤ fixedBill := by
    have p : 0 < noise := by linarith [currency.2.2.1]
    unfold fixedBill
    exact (div_nonneg p.le (sq_nonneg _)).trans (le_max_left _ _)
  constructor
  · rintro ⟨E,pos,⟨s,f⟩,m⟩
    exact ⟨s,((Edges.fixed_iff pos).mp m).trans f⟩
  · exact fun p => ⟨fixedBill,cost,p,(Edges.fixed_iff cost).mpr le_rfl⟩

theorem any_mark (always : Bool) {w o c : ℝ} (ho : 0 ≤ o) (hc : 0 ≤ c) :
    (∃ E, 0 ≤ E ∧ fixed always w o c E ∧ ∃ mark, guaranteed E mark) ↔
    o+c ≤ limit always w bestBill := by
  rw [← fixed_iff always ho hc]
  have cost : 0 ≤ bestBill := div_nonneg (by linarith [currency.2.2.1]) (sq_nonneg _)
  constructor
  · rintro ⟨E,pos,⟨s,f⟩,m⟩
    exact ⟨s,((best_iff pos).mp m).trans f⟩
  · exact fun p => ⟨bestBill,cost,p,bestMark,best_mark cost le_rfl⟩

end Reset
