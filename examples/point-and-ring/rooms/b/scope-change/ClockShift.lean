import ThreeRecords

/-! Nominal marks 0,1,3 move to 2,3,5. Bounds refer to the reference
at the corrected times. Only the first pressure link remains. -/
noncomputable section
namespace RingLab.Scope
open Real Finset RingLab.Mixture RingLab.Gauge RingLab.Band RingLab.Withdraw

inductive TurnName | early | late | long deriving DecidableEq

def nominal (extra first second : Prop) (ignored : Option TurnName) : Prop :=
  (first ∧ ignored ≠ some .early) ∨ (second ∧ ignored ≠ some .late) ∨
  (extra ∧ first ∧ second ∧ ignored ≠ some .long)

theorem old_equal (first second : Prop) (ignored : Option TurnName) :
    nominal True first second ignored ↔ nominal False first second ignored := by
  cases ignored with
  | none => simp [nominal]; tauto
  | some name =>
    cases name <;> simp [nominal]
    tauto

def retained (F : World) : Prop :=
  reading 2 F ≤ reading 2 original ∧ record 3 5 original ≤ record 3 5 F

def directTurn (F : World) := record 2 5 original ≤ record 2 5 F

theorem positive {F : World} (h : retained F) (extra : directTurn F) :
    recovered F ∧ Located F := by
  let a : Time := ⟨2,by norm_num⟩
  let b : Time := ⟨5,by norm_num⟩
  have end_time : endpoint a = b := by
    ext
    norm_num [a,b,endpoint,Axis.matchTime]
  have back : bound F (endpoint a) a := by
    rw [end_time,reverse]
    exact extra
  have recov := close F a h.1 back
  exact ⟨recov,at_band recov⟩

theorem two_short {F : World} (h : retained F)
    (early : record 2 3 original ≤ record 2 3 F) : recovered F := by
  have eq (Y : World) : record 2 3 Y + record 3 5 Y = record 2 5 Y :=
    join Y ⟨2,by norm_num⟩ ⟨3,by norm_num⟩ ⟨5,by norm_num⟩
  apply (positive h _).1
  unfold directTurn
  rw [←eq F,←eq original]
  exact add_le_add early h.2

theorem original_values :
    reading 2 original = 1/864 ∧ record 3 5 original = 1/48 ∧
    record 2 5 original = 1/24 := by
  rw [(standard (by norm_num : (0:ℝ)≤2)).1]
  unfold record original classic turn
  rw [one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num)]
  norm_num [widthAt]

def wide := mixture 7 0

theorem wide_turn {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    record a b wide = 7*(b-a)/((18+2*a)*(18+2*b)) := by
  change turn (g (strength 7 0) widths (1/2)) a b = _
  unfold turn g
  rw [intervalIntegral.integral_finsetSum (s:=Finset.univ) (fun i _ =>
    rate (legal i) ha hb (strength 7 0 i))]
  simp_rw [one_turn (legal _) ha hb]
  norm_num [Fin.sum_univ_succ,widths,strength]

theorem wide_values :
    reading 2 wide = 49/42592 ∧ record 3 5 wide = 1/48 ∧
    record 2 5 wide = 3/88 := by
  rw [wide_turn (by norm_num) (by norm_num),wide_turn (by norm_num) (by norm_num),
    wide,RingLab.Withdraw.pressure (by norm_num)]
  norm_num

theorem witness : retained wide ∧ ¬directTurn wide ∧ ¬Located wide := by
  refine ⟨?_,?_,RingLab.Withdraw.outside (a:=7) (c:=0) (by norm_num)
    (by constructor <;> norm_num)⟩
  · unfold retained
    rw [wide_values.1,original_values.1,wide_values.2.1,original_values.2.1]
    norm_num
  · unfold directTurn
    rw [wide_values.2.2,original_values.2.2]
    norm_num

def enough (extra : Prop) : Prop :=
  ∀ F : World, retained F → (extra → directTurn F) → Located F

theorem changed : enough True ∧ ¬enough False := by
  constructor
  · exact fun _ h test => (positive h (test trivial)).2
  · intro h
    exact witness.2.2 (h wide witness.1 False.elim)

/-- A nonnegative common translation can test each ordered pair of marks. -/
theorem translate (i j : ℕ) (lt : i < j) :
    ∃ c : ℝ, 0 ≤ c ∧ Axis.matchTime (2^i-1+c) = 2^j-1+c := by
  refine ⟨2^j-2^(i+1),sub_nonneg.mpr ?_,?_⟩
  · exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) lt
  · unfold Axis.matchTime
    rw [pow_succ]
    ring

#print axioms old_equal
#print axioms positive
#print axioms two_short
#print axioms original_values
#print axioms wide_turn
#print axioms wide_values
#print axioms witness
#print axioms changed
#print axioms translate
end RingLab.Scope
