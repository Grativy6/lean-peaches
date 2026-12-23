import Std

/-!
# The Quiet Room
Christopher D. Pang with Hearthline · Lean PEACHES

"No one is afraid to speak" and "everyone is afraid to speak" are the
endpoints for a single fixed issue and population. Peace in a larger sense,
motives, and the adequacy of a real survey remain outside this model.
We distinguish a promise of one endpoint from a test of that promise.
-/
namespace QuietRoom

/-! ## Can any rule distinguish the two endpoints?
The channels are relations. A given endpoint may produce many records.
The rule is required to be correct on every allowed record.
-/
section Channel
variable {R S : Type}

def Separates (a b : R → Prop) : Prop :=
  ∀ r, a r → b r → False

def Reads (a b : R → Prop) (d : R → Bool) : Prop :=
  (∀ r, a r → d r = false) ∧ (∀ r, b r → d r = true)

theorem decision_iff (a b : R → Prop) :
    (∃ d, Reads a b d) ↔ Separates a b := by
  constructor
  · rintro ⟨d,ha,hb⟩ r ar br
    exact Bool.noConfusion ((ha r ar).symm.trans (hb r br))
  · intro h
    classical
    exact ⟨fun r => decide (b r),fun r ar => decide_eq_false (h r ar),
      fun _ br => decide_eq_true br⟩

def Through (a : R → Prop) (f : R → S) (s : S) := ∃ r, a r ∧ f r = s

/-- Summaries, scores and any other deterministic postprocessing of the
same record cannot repair an overlap. -/
theorem shared_survives {a b : R → Prop} {r : R} (ha : a r) (hb : b r)
    (f : R → S) : ¬ ∃ d, Reads (Through a f) (Through b f) d := by
  intro ok
  exact (decision_iff _ _).mp ok (f r) ⟨r,ha,rfl⟩ ⟨r,hb,rfl⟩

/-- Even with an additional signal, separation is needed only within
each old record. A new measurement can vary freely across old records. -/
theorem extra_signal_iff (a b : R → S → Prop) :
    (∃ d, Reads (fun p : R × S => a p.1 p.2) (fun p => b p.1 p.2) d) ↔
      ∀ r, Separates (a r) (b r) := by
  rw [decision_iff]
  exact ⟨fun h r s => h (r,s),fun h p => h p.1 p.2⟩
end Channel

/-! ## A matched opportunity
W i means i would speak about this issue if the specified pressure were
absent. F i means i is afraid to speak. In this idealized model fear
blocks speech, and removing it changes nothing else. Whether a real
intervention obeys those assumptions requires independent evidence.
-/
section Room
variable {P : Type}

def Public (W F : P → Prop) (i : P) : Prop := W i ∧ ¬ F i
def Quiet (W F : P → Prop) : Prop := ∀ i, ¬ Public W F i
def Clear (F : P → Prop) : Prop := ∀ i, ¬ F i
def Afraid (F : P → Prop) : Prop := ∀ i, F i
def Mixed (F : P → Prop) : Prop := (∃ i, F i) ∧ (∃ i, ¬ F i)
def Holds (A : (P → Prop) → Prop) (c : (P → Prop) → Prop) : Prop :=
  (∃ F, A F) ∧ ∀ F, A F → c F

/-- For any schedule, including one with infinitely many opportunities,
the two endpoints have identical public records if nobody wishes to speak. -/
theorem silent_twins {T : Type} (W : T → P → Prop) (empty : ∀ t i, ¬ W t i) :
    ∀ t i, Public (W t) (fun _ => False) i ↔ Public (W t) (fun _ => True) i :=
  fun t i => ⟨fun h => (empty t i h.1).elim,fun h => (empty t i h.1).elim⟩

/-- The same quiet public room is possible with nobody afraid and
nothing to raise, or everyone afraid with something to raise. -/
theorem public_collision (P : Type) :
    Quiet (fun _ : P => False) (fun _ => False) ∧
    Quiet (fun _ : P => True) (fun _ => True) :=
  ⟨fun _ h => h.1, fun _ h => h.2 trivial⟩

/-- For a known protected response W, these are *all* the explanations
of complete public silence. Each unresponsive person's flag stays free. -/
theorem quiet_iff (W F : P → Prop) :
    Quiet W F ↔ ∀ i, W i → F i := by
  constructor
  · exact fun q i w => Classical.byContradiction fun nf => q i ⟨w,nf⟩
  · exact fun inc i h => h.2 (inc i h.1)

theorem all_fits (W : P → Prop) : Quiet W (fun _ => True) := fun _ h => h.2 trivial

/-- The smallest compatible fear profile is W itself. -/
theorem least_fits (W : P → Prop) : Quiet W W := fun _ h => h.2 h.1

/-- Under the external promise of either extreme, one returning
voice rules out the no-fear endpoint. No promise is used in the premise. -/
theorem rules_out_clear_iff (W : P → Prop) :
    (¬ ∃ F, Quiet W F ∧ Clear F) ↔ ∃ i, W i := by
  constructor
  · intro h
    exact Classical.byContradiction fun none =>
      h ⟨W, least_fits W, fun i hi => none ⟨i,hi⟩⟩
  · rintro ⟨i,w⟩ ⟨F,q,c⟩
    exact c i ((quiet_iff _ _).mp q i w)

theorem endpoint_promise_iff (W : P → Prop) [Nonempty P] :
    Holds (fun F => Quiet W F ∧ (Clear F ∨ Afraid F)) Afraid ↔ ∃ i, W i := by
  constructor
  · intro h
    apply (rules_out_clear_iff _).mp
    rintro ⟨F,q,c⟩
    obtain ⟨i⟩ := ‹Nonempty P›
    exact c i (h.2 F ⟨q,.inl c⟩ i)
  · intro w
    refine ⟨⟨_, all_fits W, .inr (fun _ => trivial)⟩,?_⟩
    rintro F ⟨q,c|a⟩
    · exact ((rules_out_clear_iff _).mpr w ⟨F,q,c⟩).elim
    · exact a

/-- Remove the promise and the existential changes to a universal. -/
theorem everyone_iff (W : P → Prop) :
    Holds (Quiet W) Afraid ↔ ∀ i, W i :=
  ⟨fun h => h.2 W (least_fits W),
   fun all => ⟨⟨_,all_fits W⟩,fun F q i => (quiet_iff W F).mp q i (all i)⟩⟩

theorem cannot_clear (W : P → Prop) [Nonempty P] :
    ¬ Holds (Quiet W) Clear := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty P›
  exact h.2 _ (all_fits W) i trivial

/-- Exactly when mixed and all-afraid histories both fit. -/
theorem mixed_iff (W : P → Prop) [DecidableEq P] :
    (∃ F, Quiet W F ∧ Mixed F) ↔ ∃ i j, i ≠ j ∧ ¬ W j := by
  constructor
  · rintro ⟨F,q,⟨i,fi⟩,j,nj⟩
    exact ⟨i,j,fun e => nj (e ▸ fi),fun h => nj ((quiet_iff _ _).mp q j h)⟩
  · rintro ⟨i,j,ne,nj⟩
    exact ⟨fun a => a ≠ j,(quiet_iff _ _).mpr (fun a h e => nj (e ▸ h)),
      ⟨i,ne⟩,j,fun ne' => ne' rfl⟩

/-- Break the stability assumption. A new reason to speak and release from
fear can give the same before-and-after record even for a single person. -/
theorem changed_topic :
    let never := fun _ : Unit => False
    let always := fun _ : Unit => True
    Quiet always always ∧ Quiet never never ∧
      (∀ i, Public always never i) ∧ Clear never ∧ Afraid always := by
  exact ⟨fun _ h => h.2 trivial,fun _ h => h.1,fun _ => ⟨trivial,id⟩,
    fun _ => id, fun _ => trivial⟩

end Room
end QuietRoom

/-! ## A separate channel for voluntary anonymous reports
Each person occupies exactly one slot. y reports fear, s reports no fear,
u passes. Up to e submitted answers may be wrong. No statistical or
independence assumptions. A pass says nothing about that person's state.
The population is fixed, and y+s+u is known. -/
namespace QuietRoom.Tally

def Fits (y s u e k : Nat) : Prop :=
  ∃ a b c : Nat, a ≤ y ∧ b ≤ s ∧ c ≤ u ∧ y - a + b ≤ e ∧ k = a + b + c

/-- a, b and c count the people actually afraid in the three groups.
Construct an allocation for EVERY integer between the bounds. -/
theorem range_iff (y s u e k : Nat) :
    Fits y s u e k ↔ y - e ≤ k ∧ k ≤ y + s + u - (s - e) := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,budget,eq⟩
    omega
  · intro h
    by_cases small : k ≤ y
    · exact ⟨k,0,0,by omega⟩
    by_cases middle : k ≤ y + u
    · exact ⟨y,0,k-y,by omega⟩
    · exact ⟨y,k-y-u,u,by omega⟩

theorem live (y s u e : Nat) : Fits y s u e y := ⟨y,0,0,by omega⟩

theorem clear_possible (y s u e : Nat) : Fits y s u e 0 ↔ y ≤ e := by
  rw [range_iff]
  omega

theorem all_possible (y s u e : Nat) :
    Fits y s u e (y+s+u) ↔ s ≤ e := by
  rw [range_iff]
  omega

theorem mixed_forced (y s u e : Nat) :
    (∀ k, Fits y s u e k → 0 < k ∧ k < y+s+u) ↔ e < y ∧ e < s := by
  constructor
  · intro h
    have a := mt (fun f => (h 0 f).1) (Nat.lt_irrefl 0)
    have b := mt (fun f => (h (y+s+u) f).2) (Nat.lt_irrefl _)
    rw [clear_possible] at a
    rw [all_possible] at b
    omega
  · intro h k hk
    rw [range_iff] at hk
    omega

theorem clear_forced (y s u e : Nat) (pos : 0 < y+s+u) :
    (∀ k, Fits y s u e k → k = 0) ↔ y = 0 ∧ u = 0 ∧ e = 0 := by
  constructor
  · intro h
    have top := h (y+s+u-(s-e)) ((range_iff _ _ _ _ _).mpr (by omega))
    omega
  · intro h k hk
    rw [range_iff] at hk
    omega

theorem all_forced (y s u e : Nat) (pos : 0 < y+s+u) :
    (∀ k, Fits y s u e k → k = y+s+u) ↔ s = 0 ∧ u = 0 ∧ e = 0 := by
  constructor
  · intro h
    have bot := h (y-e) ((range_iff _ _ _ _ _).mpr (by omega))
    omega
  · intro h k hk
    rw [range_iff] at hk
    omega

/-- With a promise of one of the two endpoints, a particular tally
identifies that endpoint exactly when one count exceeds the error budget
and the other does not. Both exceeding the budget refutes the promise. -/
theorem one_endpoint (y s u e : Nat) :
    ((Fits y s u e 0 ∧ ¬ Fits y s u e (y+s+u)) ∨
     (Fits y s u e (y+s+u) ∧ ¬ Fits y s u e 0)) ↔
       (y ≤ e ∧ e < s) ∨ (s ≤ e ∧ e < y) := by
  rw [clear_possible, all_possible]
  omega

/-- At fixed response count r, the number of yeses determines the tally.
These predicates describe possible observations at the two endpoints. -/
def FromClear (r u e y : Nat) := y ≤ r ∧ Fits y (r-y) u e 0
def FromAll (r u e y : Nat) := y ≤ r ∧ Fits y (r-y) u e (r+u)

theorem clear_records (r u e y : Nat) : FromClear r u e y ↔ y ≤ r ∧ y ≤ e := by
  rw [FromClear, clear_possible]

theorem all_records (r u e y : Nat) : FromAll r u e y ↔ y ≤ r ∧ r-y ≤ e := by
  unfold FromAll
  rw [range_iff]
  omega

def detector (e y : Nat) : Bool := decide (e < y)

theorem detector_works (r u e : Nat) (enough : 2*e < r) :
    Reads (FromClear r u e) (FromAll r u e) (detector e) := by
  constructor
  · intro y h
    rw [clear_records] at h
    exact decide_eq_false (by omega : ¬ e < y)
  · intro y h
    rw [all_records] at h
    exact decide_eq_true (by omega : e < y)

/-- A common tally built explicitly. Either endpoint can explain it. -/
theorem shared_tally (r u e : Nat) (short : r ≤ 2*e) :
    FromClear r u e (r-e) ∧ FromAll r u e (r-e) := by
  rw [clear_records,all_records]
  omega

/-- Sharp worst-case threshold for the promised binary problem.
Use on nonempty populations. The logical labels overlap on an empty one. -/
theorem threshold (r u e : Nat) :
    (∃ d, Reads (FromClear r u e) (FromAll r u e) d) ↔ 2*e < r := by
  constructor
  · intro good
    by_cases h : r ≤ 2*e
    · obtain ⟨a,b⟩ := shared_tally r u e h
      exact ((decision_iff _ _).mp good _ a b).elim
    · omega
  · exact fun h => ⟨detector e,detector_works r u e h⟩

theorem three_answers (u : Nat) :
    (∃ d, Reads (FromClear 3 u 1) (FromAll 3 u 1) d) ∧
    ¬ ∃ d, Reads (FromClear 2 u 1) (FromAll 2 u 1) d :=
  ⟨(threshold _ _ _).mpr (by decide),fun h =>
    (by decide : ¬ 2*1 < 2) ((threshold _ _ _).mp h)⟩

end QuietRoom.Tally

/-! ## What if the same pressure can silence the measurement?

The ideal record is a set of signals. The channel may erase any subset
outside K, including all of them at once. Inside K it is faithful. No
insertion or fabrication is allowed here. This is a different channel
from the bounded-error tally above. -/
namespace QuietRoom.Erasure
variable {I : Type}

def CanShow (K ideal seen : I → Prop) : Prop :=
  (∀ i, seen i → ideal i) ∧ (∀ i, K i → ideal i → seen i)

def Records (K : I → Prop) (source : (I → Prop) → Prop) (seen : I → Prop) :=
  ∃ ideal, source ideal ∧ CanShow K ideal seen

def Different (K a b : I → Prop) : Prop :=
  ∃ i, K i ∧ ((a i ∧ ¬ b i) ∨ (b i ∧ ¬ a i))

/-- Only reliable coordinates can guarantee a distinction. If two ideal
records agree on them, delete every optional signal on both sides. -/
theorem protection_iff (K : I → Prop) (A B : (I → Prop) → Prop) :
    (∃ d, Reads (Records K A) (Records K B) d) ↔
      ∀ a b, A a → B b → Different K a b := by
  rw [decision_iff]
  constructor
  · intro sep a b ha hb
    apply Classical.byContradiction
    intro same
    let t := fun i => K i ∧ a i
    have left : CanShow K a t := ⟨fun _ h => h.2,fun _ k h => ⟨k,h⟩⟩
    have right : CanShow K b t := by
      constructor
      · exact fun i h => Classical.byContradiction fun nb =>
          same ⟨i,h.1,.inl ⟨h.2,nb⟩⟩
      · exact fun i k hi => ⟨k,Classical.byContradiction fun na =>
          same ⟨i,k,.inr ⟨hi,na⟩⟩⟩
    exact sep t ⟨a,ha,left⟩ ⟨b,hb,right⟩
  · rintro diff t ⟨a,ha,subA,keepA⟩ ⟨b,hb,subB,keepB⟩
    obtain ⟨i,k,⟨yes,no⟩|⟨yes,no⟩⟩ := diff a b ha hb
    · exact no (subB i (keepA i k yes))
    · exact no (subA i (keepB i k yes))

theorem no_protection {A B : (I → Prop) → Prop}
    (a : ∃ r, A r) (b : ∃ r, B r) :
    ¬ ∃ d, Reads (Records (fun _ => False) A) (Records (fun _ => False) B) d := by
  obtain ⟨r,ha⟩ := a
  obtain ⟨s,hb⟩ := b
  intro h
  obtain ⟨_,f,_⟩ := (protection_iff _ _ _).mp h r s ha hb
  exact f

end QuietRoom.Erasure
