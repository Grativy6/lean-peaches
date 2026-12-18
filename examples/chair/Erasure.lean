import Handoff

/- Two kinds of loss. The public transport in Handoff.lean can lose a
whole decision. Here a private reader first loses one or more votes.
The expected roster and the fact of missingness remain independently
available. A deliberately weaker receiver drops that distinction too. -/
namespace Chair.Loss
variable {n : Nat}

abbrev Evidence (n : Nat) := Fin n → Option Bool

/-- Every completion agrees with each known choice. -/
def Fits (e : Evidence n) (v : Votes n) :=
  ∀ i, e i = none ∨ e i = some (v i)

def fill (e : Evidence n) (b : Bool) : Votes n := fun i => (e i).getD b

def gap (e : Evidence n) : Bool := decide (∃ i, e i = none)

/-- A reader using "no visible objection" to clear the consent gate. -/
def permissive (e : Evidence n) : Bool := unanimous (fill e true)

def judge (e : Evidence n) : Status :=
  if permissive e then
    if unanimous (fill e false) then .ready else .unknown
  else .hold

def report (s r : Nat) (e : Evidence n) : Receipt := ⟨s,r,judge e,gap e⟩

theorem extremes_fit (e : Evidence n) (b : Bool) : Fits e (fill e b) := by
  intro i
  cases h : e i <;> simp [fill,h]

theorem floor_yes {e : Evidence n} {v : Votes n} (h : Fits e v)
    (low : unanimous (fill e false) = true) : unanimous v = true := by
  simp only [unanimous,decide_eq_true_eq] at low ⊢
  intro i
  have a := low i
  rcases h i with m|m
  · simp [fill,m] at a
  · simpa [fill,m] using a

theorem ceiling_yes {e : Evidence n} {v : Votes n} (h : Fits e v)
    (yes : unanimous v = true) : permissive e = true := by
  simp only [permissive,unanimous,decide_eq_true_eq] at yes ⊢
  intro i
  rcases h i with m|m <;> simp [fill,m,yes i]

theorem hold_iff (e : Evidence n) :
    judge e = .hold ↔ ∀ v, Fits e v → unanimous v = false := by
  constructor
  · intro blocked v fits
    apply Bool.eq_false_iff.mpr
    intro yes
    have good := ceiling_yes fits yes
    unfold judge at blocked
    rw [good] at blocked
    simp at blocked
    split at blocked <;> contradiction
  · intro all
    have h : permissive e = false := all _ (extremes_fit e true)
    simp [judge,h]

theorem ready_iff (e : Evidence n) :
    judge e = .ready ↔ ∀ v, Fits e v → unanimous v = true := by
  constructor
  · intro ready v fits
    apply floor_yes fits
    unfold judge at ready
    cases a : unanimous (fill e false) <;> simp [a] at ready ⊢
    split at ready <;> contradiction
  · intro h
    have upper : permissive e = true := h _ (extremes_fit e true)
    have lower := h _ (extremes_fit e false)
    simp [judge,upper,lower]

theorem unknown_iff (e : Evidence n) :
    judge e = .unknown ↔
    (∃ v, Fits e v ∧ unanimous v = false) ∧
    (∃ v, Fits e v ∧ unanimous v = true) := by
  constructor
  · intro h
    have hi : permissive e = true := by
      cases a : permissive e
      · simp [judge,a] at h
      · rfl
    have lo : unanimous (fill e false) = false := by
      cases a : unanimous (fill e false)
      · rfl
      · simp [judge,a,hi] at h
    exact ⟨⟨_,extremes_fit e false,lo⟩,⟨_,extremes_fit e true,hi⟩⟩
  · rintro ⟨⟨v,a,b⟩,⟨w,c,d⟩⟩
    cases h : judge e
    · have := (hold_iff _).mp h _ c
      simp [this] at d
    · have := (ready_iff _).mp h _ a
      simp [this] at b
    · rfl

/-- A private evidence transfer may retain or lose a vote, never alter it. -/
def transmit (v : Votes n) (keep : Fin n → Bool) : Evidence n :=
  fun i => if keep i then some (v i) else none

theorem original_fits (v : Votes n) (keep : Fin n → Bool) :
    Fits (transmit v keep) v := by
  intro i
  unfold transmit
  split <;> simp

theorem no_false_ready (v : Votes n) (keep : Fin n → Bool)
    (pass : judge (transmit v keep) = .ready) : unanimous v = true :=
  (ready_iff _).mp pass _ (original_fits v keep)

theorem known_no {e : Evidence n} (i : Fin n) (p : e i = some false) :
    judge e = .hold := by
  apply (hold_iff e).mpr
  intro v h
  apply Bool.eq_false_iff.mpr
  intro yes
  have y := (of_decide_eq_true yes : ∀ j, v j = true)
  have fact := h i
  simp [p,y] at fact

theorem gap_blocks {e : Evidence n} (i : Fin n) (p : e i = none) :
    gap e = true ∧ judge e ≠ .ready := by
  have existsGap : ∃ j, e j = none := ⟨i,p⟩
  refine ⟨decide_eq_true existsGap, ?_⟩
  intro clear
  have yes := (ready_iff e).mp clear _ (extremes_fit e false)
  have h := (of_decide_eq_true yes : ∀ j, fill e false j = true) i
  simp [fill,p] at h

theorem hold_with_gap {e : Evidence n} (s r : Nat) (i j : Fin n)
    (p : e i = some false) (lost : e j = none) :
    report s r e = ⟨s,r,.hold,true⟩ := by
  rw [report, known_no i p,(gap_blocks j lost).1]

/-- Reading a complete private record agrees with the ordinary public view. -/
theorem intact (g : Gate n) :
    report g.scope g.rev (transmit g.choices (fun _ => true)) = publishView g := by
  have eq (v : Bool) : fill (transmit g.choices (fun _ => true)) v = g.choices := by
    funext i; simp [fill,transmit]
  have full : gap (transmit g.choices (fun _ => true)) = false := by
    simp [gap,transmit]
  unfold report publishView
  rw [full,judge,permissive,eq,eq]
  cases h : unanimous g.choices <;> rfl

/-- If the same rostered seat disappears, either underlying choice now
gives the same partial evidence, including the location of the gap. -/
def erase (i : Fin n) (v : Votes n) : Evidence n :=
  transmit v (fun j => decide (j ≠ i))

theorem erasure_collision (i : Fin n) :
    erase i (onlyNo i) = erase i (allYes n) := by
  funext j
  by_cases eq : j = i <;> simp [erase,transmit,eq,onlyNo,allYes]

theorem loss_cannot_decode (i : Fin n) :
    ¬ ∃ decode : Evidence n → Bool, ∀ v : Votes n,
      decode (erase i v) = unanimous v := by
  rintro ⟨decode,good⟩
  have a := congrArg decode (erasure_collision i)
  rw [good,good] at a
  have yes : unanimous (allYes n) = true := by simp [unanimous,allYes]
  rw [yes] at a
  have := (of_decide_eq_true a : ∀ j, onlyNo i j = true) i
  simp [onlyNo] at this

/-- Any reader passing the erased Yes must also pass the erased No. -/
theorem accepts_both (i : Fin n) (reader : Evidence n → Bool)
    (acceptYes : reader (erase i (allYes n)) = true) :
    reader (erase i (onlyNo i)) = true := by
  rw [erasure_collision,acceptYes]

theorem erased_unknown (s r : Nat) (i : Fin n) :
    report s r (erase i (onlyNo i)) = absent s r := by
  have missing : erase i (onlyNo i) i = none := by simp [erase,transmit]
  have g := (gap_blocks i missing).1
  have e : judge (erase i (onlyNo i)) = .unknown := by
    apply (unknown_iff _).mpr
    refine ⟨⟨onlyNo i, original_fits _ _,?_⟩,⟨allYes n,?_,?_⟩⟩
    · apply Bool.eq_false_iff.mpr
      intro y
      have := (of_decide_eq_true y : ∀ j, onlyNo i j = true) i
      simp [onlyNo] at this
    · rw [erasure_collision]
      exact original_fits _ _
    · simp [unanimous,allYes]
  rw [report,g,e]
  rfl

/-- Explicit counterexample to treating absence of an objection as consent. -/
theorem dropped_no_passes (i : Fin n) :
    unanimous (onlyNo i) = false ∧ permissive (erase i (onlyNo i)) = true := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro y
    have := (of_decide_eq_true y : ∀ j, onlyNo i j = true) i
    simp [onlyNo] at this
  · apply accepts_both
    simp only [permissive,unanimous,decide_eq_true_eq]
    intro j
    by_cases eq : j = i <;> simp [erase,fill,allYes,transmit,eq]

/-- Two actual revisions. The same owner either reaffirms No or changes
to Yes. The version increments in both worlds. -/
def revise (s r : Nat) (i : Fin n) (b : Bool) : Gate n :=
  update (start s r i) (self (start s r i) i b)

theorem still_no (s r : Nat) (i : Fin n) :
    (revise s r i false).choices = onlyNo i := by
  funext j
  by_cases eq : j = i
  · subst j
    rw [revise,self_sets]
    simp [onlyNo]
  · exact local_only (start s r i) (self _ i false) j eq

theorem now_yes (s r : Nat) (i : Fin n) :
    (revise s r i true).choices = allYes n := by
  funext j
  by_cases eq : j = i
  · subst j; exact self_sets _ _ _
  · rw [revise,local_only _ _ j (show j ≠ i from eq)]
    simp [start,onlyNo,eq,allYes]

theorem same_version_fork (s r : Nat) (i : Fin n) :
    publishView (revise s r i false) = ⟨s,r+1,.hold,false⟩ ∧
    publishView (revise s r i true) = ⟨s,r+1,.ready,false⟩ ∧
    erase i (revise s r i false).choices = erase i (revise s r i true).choices := by
  refine ⟨owner_withdraws (start s r i) i,owner_lifts s r i,?_⟩
  rw [still_no,now_yes,erasure_collision]

/-- The fact of loss follows every later relay, for either original choice. -/
theorem missing_travels (s r : Nat) (i : Fin n) (b : Bool) (route : List Bool) :
    relay (report s (r+1) (erase i (revise s r i b).choices)) route = absent s (r+1) := by
  cases b
  · rw [still_no,erased_unknown,silence_persists]
  · rw [now_yes,← erasure_collision i,erased_unknown,silence_persists]

/-- A deliberately lossy translator fills the gap and presents the result
as complete. Defaulting to true is exactly the permissive rule above. -/
def invent (s r : Nat) (e : Evidence n) (guess : Bool) : Receipt :=
  ⟨s,r,if unanimous (fill e guess) then .ready else .hold,false⟩

theorem forged_yes (s r : Nat) (i : Fin n) :
    invent s (r+1) (erase i (revise s r i false).choices) true =
    publishView (revise s r i true) := by
  have a := (same_version_fork s r i).2.1
  rw [still_no,a]
  have yes : unanimous (fill (erase i (onlyNo i)) true) = true :=
    (dropped_no_passes i).2
  simp [invent,yes]

theorem forged_no (s r : Nat) (i : Fin n) :
    invent s (r+1) (erase i (revise s r i true).choices) false =
    publishView (revise s r i false) := by
  rw [now_yes,(same_version_fork s r i).1]
  have blocked : unanimous (fill (erase i (allYes n)) false) = false := by
    apply Bool.eq_false_iff.mpr
    intro y
    have h := (of_decide_eq_true y : ∀ j, fill (erase i (allYes n)) false j = true) i
    simp [fill,erase,transmit] at h
  simp [invent,blocked]

/-- Once the erasure is misreported as complete, a faithful chain
reproduces the false clearance exactly as if the owner had lifted the No. -/
theorem false_clearance_travels (s r : Nat) (i : Fin n) (route : List Bool)
    (intact : route.all id = true) :
    relay (invent s (r+1) (erase i (revise s r i false).choices) true) route =
      ⟨s,r+1,.ready,false⟩ ∧
    (publishView (revise s r i false)).status = .hold := by
  rw [forged_yes,(same_version_fork s r i).2.1,delivery,intact,
      (same_version_fork s r i).1]
  exact ⟨rfl,rfl⟩

/-- For any downstream function, even one reading the whole receipt,
the forged clearance is indistinguishable from the genuine one. -/
theorem no_downstream_repair (s r : Nat) (i : Fin n) :
    ¬ ∃ check : Receipt → Bool,
      check (publishView (revise s r i true)) = true ∧
      check (invent s (r+1) (erase i (revise s r i false).choices) true) = false := by
  rintro ⟨check,good,bad⟩
  rw [forged_yes,good] at bad
  contradiction

/-- An owner may make a fresh decision despite the historical gap.
The new decision cannot retrospectively settle what was lost. -/
theorem same_after_renewal (s r : Nat) (i : Fin n) (b : Bool) :
    let after := revise s r i b
    (publishView (update after (self after i true))).status = .ready ∧
    report s (r+1) (erase i after.choices) = absent s (r+1) := by
  dsimp only
  constructor
  · apply (ready_after_yes _ _).mpr
    intro j ne
    rw [revise,local_only _ _ j (show j ≠ i from ne)]
    simp [start,onlyNo,ne]
  · exact missing_travels s r i b []

end Chair.Loss

#print axioms Chair.Loss.hold_iff
#print axioms Chair.Loss.ready_iff
#print axioms Chair.Loss.unknown_iff
#print axioms Chair.Loss.dropped_no_passes
#print axioms Chair.Loss.missing_travels
#print axioms Chair.Loss.false_clearance_travels
#print axioms Chair.Loss.no_downstream_repair
#print axioms Chair.Loss.same_after_renewal
