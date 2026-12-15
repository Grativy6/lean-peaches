import Directed

/-! Four pressure links, the three shorter return routes through marks
15,17,21, and a possible direct return from 29 to 14. -/
noncomputable section
namespace RingLab.VisitExample
open Real RingLab.Mixture RingLab.Gauge RingLab.Band RingLab.Withdraw

/-- If the direct return differs, Alice is excluded on the last visit.
At most one change among the last three visits leaves a second route.
Each of the three shorter paths uses separate interval names. -/
theorem alternative {a b : Nat} (ne : a≠b) (first second : Nat)
    (one : first=second ∨ second=a) : first≠a ∨ second≠b := by
  by_contra! bad
  rcases one with h|h
  · exact ne (bad.1.symm.trans (h.trans bad.2))
  · exact ne (h.symm.trans bad.2)

def available (F : World) :=
  reading 14 F ≤ reading 14 original ∧
  record 15 29 original ≤ record 15 29 F ∧
  record 17 29 original ≤ record 17 29 F ∧
  record 21 29 original ≤ record 21 29 F

def full (F : World) := record 14 29 original ≤ record 14 29 F

theorem closed {F : World} (p : available F) (turn : full F) :
    recovered F ∧ Located F := by
  let lo : Time := ⟨14,by norm_num⟩
  let hi : Time := ⟨29,by norm_num⟩
  have e : endpoint lo = hi := by ext; norm_num [lo,hi,endpoint,Axis.matchTime]
  have back : bound F (endpoint lo) lo := by
    rw [e,reverse]
    exact turn
  have h := close F lo p.1 back
  exact ⟨h,at_band h⟩

def wide : World :=
  ⟨g (fun _ : Unit => 33/20) (fun _ => 14) (1/2),Unit,inferInstance,
    fun _ => 33/20,fun _ => 14,fun _ => by norm_num,rfl⟩

theorem profile (t : ℝ) :
    wide.val t = ω (33/20) (width 14 (1/2) t) := by
  funext q
  simp [wide,g]

theorem readings :
    reading 14 original = 1/108000 ∧ reading 14 wide = 121/13171200 ∧
    record 15 29 original = 7/960 ∧ record 15 29 wide = 7/960 ∧
    record 17 29 original = 1/180 ∧ record 17 29 wide = 11/1920 ∧
    record 21 29 original = 1/330 ∧ record 21 29 wide = 11/3360 ∧
    record 14 29 original = 1/120 ∧ record 14 29 wide = 11/1344 := by
  have p : reading 14 wide = 121/13171200 := by
    rw [reading,well,innerP,profile,
      (atom (by norm_num [width]) (by norm_num [width]) _ _).2]
    norm_num [width]
  rw [p,(standard (by norm_num : (0:ℝ)≤14)).1]
  simp only [record,turn,profile,original,classic]
  rw [one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num)]
  norm_num [widthAt]

theorem peak (q : ℝ) (ne : q≠10) :
    Mixture.speed (wide.val 3) q < Mixture.speed (wide.val 3) 10 := by
  rw [profile,show width (14:ℝ) (1/2) 3 = 20 by norm_num [width]]
  change speedSq (33/20) 20 q < speedSq (33/20) 20 10
  rw [show (10:ℝ) = 20/2 by norm_num]
  exact RingLab.unique (by norm_num) (by norm_num) (by norm_num;exact ne)

theorem open_record : available wide ∧ ¬full wide ∧ ¬Located wide := by
  obtain ⟨p,r,a,b,c,d,f,g,h,k⟩ := readings
  refine ⟨?_,?_,?_⟩
  · rw [available,p,r,a,b,c,d,f,g]
    norm_num
  · rw [full,h,k]
    norm_num
  · rintro ⟨⟨q,hq,best⟩,loc⟩
    have edge := (loc q hq best).2
    exact (peak q (by linarith)).not_ge (best 10 (by norm_num))

def decides (extra : Prop) :=
  ∀ F : World, available F → (extra → full F) → Located F

theorem separate : decides True ∧ ¬decides False := by
  refine ⟨fun _ h use => (closed h (use trivial)).2,?_⟩
  intro h
  exact open_record.2.2 (h wide open_record.1 False.elim)

#print axioms alternative
#print axioms closed
#print axioms profile
#print axioms readings
#print axioms peak
#print axioms open_record
#print axioms separate
end RingLab.VisitExample
