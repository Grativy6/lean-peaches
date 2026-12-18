import Std

/- A toy consent gate for one performance, audience and use. No cryptography.
   The authenticated origin and the current private record come from the host.
   An open gate is one prerequisite, never an order to publish. -/
namespace Chair

abbrev Votes (n : Nat) := Fin n → Bool
variable {n : Nat}

def unanimous (v : Votes n) := decide (∀ i, v i = true)
def allYes (n : Nat) : Votes n := fun _ => true
def onlyNo (i : Fin n) : Votes n := fun j => decide (j ≠ i)

inductive Status where
  | hold
  | ready
  | unknown
  deriving DecidableEq, Repr

structure Receipt where
  scope : Nat
  rev : Nat
  status : Status
  loss : Bool
  deriving DecidableEq, Repr

/-- The private gate holds choices, not the reasons behind them. A single
revision orders changes to this one scope. -/
structure Gate (n : Nat) where
  scope : Nat
  rev : Nat
  choices : Votes n
  roster : 0 < n

def publishView (g : Gate n) : Receipt :=
  ⟨g.scope, g.rev, if unanimous g.choices then .ready else .hold, false⟩

def start (scope rev : Nat) (i : Fin n) : Gate n :=
  ⟨scope, rev, onlyNo i, Nat.zero_lt_of_lt i.isLt⟩

/-- The first argument is the authenticated principal supplied independently
of the requested target. Failure to authenticate is none. -/
structure Event (n : Nat) where
  principal : Option (Fin n)
  target : Fin n
  scope : Nat
  base : Nat
  choice : Bool

def Admitted (g : Gate n) (e : Event n) : Prop :=
  e.principal = some e.target ∧ e.scope = g.scope ∧ e.base = g.rev

instance (g : Gate n) (e : Event n) : Decidable (Admitted g e) := by
  unfold Admitted
  infer_instance

def update (g : Gate n) (e : Event n) : Gate n :=
  if Admitted g e then
    { g with rev := g.rev+1, choices := fun i => if i = e.target then e.choice else g.choices i }
  else g

def self (g : Gate n) (i : Fin n) (choice : Bool) : Event n :=
  ⟨some i,i,g.scope,g.rev,choice⟩

theorem self_allowed (g : Gate n) (i : Fin n) (b : Bool) : Admitted g (self g i b) := by
  simp [Admitted,self]

theorem invalid_unchanged (g : Gate n) (e : Event n) (bad : ¬Admitted g e) :
    update g e = g := by simp [update,bad]

theorem local_only (g : Gate n) (e : Event n) (j : Fin n) (ne : j ≠ e.target) :
    (update g e).choices j = g.choices j := by
  unfold update
  split <;> simp [ne]

/-- Necessity and sufficiency for a real change of either kind. -/
theorem change_iff (g : Gate n) (e : Event n) (i : Fin n) :
    (update g e).choices i ≠ g.choices i ↔
    Admitted g e ∧ e.principal = some i ∧ e.choice ≠ g.choices i := by
  by_cases valid : Admitted g e
  · rw [update,ite_eq_left valid]
    have origin := valid.1
    by_cases same : i = e.target
    · simp [valid,same,origin]
    · simp [valid,same,origin,Ne.symm same]
  · simp [invalid_unchanged _ _ valid,valid]

theorem self_sets (g : Gate n) (i : Fin n) (b : Bool) :
    (update g (self g i b)).choices i = b := by
  rw [update,ite_eq_left (self_allowed g i b)]
  simp [self]

theorem new_revision (g : Gate n) (e : Event n) (h : Admitted g e) :
    (update g e).rev = g.rev+1 ∧ (update g e).scope = g.scope := by
  simp [update,h]

theorem stale (g : Gate n) (e : Event n) (old : e.base ≠ g.rev) :
    update g e = g := invalid_unchanged _ _ (fun h => old h.2.2)

theorem wrong_scope (g : Gate n) (e : Event n) (wrong : e.scope ≠ g.scope) :
    update g e = g := invalid_unchanged _ _ (fun h => wrong h.2.1)

theorem refused (g : Gate n) (i : Fin n) (h : g.choices i = false) :
    publishView g = ⟨g.scope,g.rev,.hold,false⟩ := by
  have blocked : ¬ ∀ j, g.choices j = true := by
    intro every
    have := every i
    simp [h] at this
  simp [publishView,unanimous,blocked]

theorem public_hold (s r : Nat) (i : Fin n) :
    publishView (start s r i) = ⟨s,r,.hold,false⟩ :=
  refused _ i (by simp [start,onlyNo])

theorem same_receipt (s r : Nat) (i j : Fin n) :
    publishView (start s r i) = publishView (start s r j) := by
  rw [public_hold,public_hold]

theorem no_public_decoder (s r : Nat) (i j : Fin n) (ne : i ≠ j) :
    ¬ ∃ decode : Receipt → Fin n, ∀ x, decode (publishView (start s r x)) = x := by
  rintro ⟨decode,correct⟩
  have e := congrArg decode (same_receipt s r i j)
  rw [correct,correct] at e
  exact ne e

theorem clear_iff (g : Gate n) :
    (publishView g).status = .ready ↔ ∀ i, g.choices i = true := by
  by_cases h : ∀ i, g.choices i = true <;> simp [publishView,unanimous,h]

/-- A new Yes clears precisely when every other current answer is Yes. -/
theorem ready_after_yes (g : Gate n) (i : Fin n) :
    (publishView (update g (self g i true))).status = .ready ↔
      ∀ j, j ≠ i → g.choices j = true := by
  rw [clear_iff,update,ite_eq_left (self_allowed g i true)]
  change (∀ j, (if j = i then true else g.choices j) = true) ↔ _
  constructor
  · intro h j ne
    simpa [ne] using h j
  · intro h j
    split
    · rfl
    next ne => exact h j ne

theorem owner_lifts (s r : Nat) (i : Fin n) :
    publishView (update (start s r i) (self (start s r i) i true)) =
      ⟨s,r+1,.ready,false⟩ := by
  have yes := (ready_after_yes (start s r i) i).mpr (by
    intro j ne
    simp [start,onlyNo,ne])
  have info := new_revision (start s r i) _ (self_allowed _ i true)
  unfold publishView at *
  simp only at yes
  rw [yes,info.1,info.2]
  rfl

theorem owner_withdraws (g : Gate n) (i : Fin n) :
    publishView (update g (self g i false)) = ⟨g.scope,g.rev+1,.hold,false⟩ := by
  have info := new_revision g _ (self_allowed g i false)
  rw [refused _ i (self_sets g i false), info.1,info.2]

theorem another_yes (s r : Nat) (i j : Fin n) (ne : i ≠ j) :
    publishView (update (start s r i) (self (start s r i) j true)) =
      ⟨s,r+1,.hold,false⟩ := by
  have info := new_revision (start s r i) _ (self_allowed _ j true)
  have keeps := local_only (start s r i) (self (start s r i) j true) i ne
  rw [refused _ i (keeps.trans (by simp [start,onlyNo])),info.1,info.2]
  rfl

/-- Exactly the same authenticated input at the same version, with identical
public records. Losing the private link makes the correct update impossible. -/
theorem public_alone_fails (s r : Nat) (i j : Fin n) (ne : i ≠ j) :
    ¬ ∃ next : Receipt → Event n → Status, ∀ k a : Fin n,
      next (publishView (start s r k)) (self (start s r k) a true) =
      (publishView (update (start s r k) (self (start s r k) a true))).status := by
  rintro ⟨f,h⟩
  have a := h i i
  have b := h j i
  rw [owner_lifts,public_hold] at a
  rw [another_yes _ _ _ _ (Ne.symm ne),public_hold] at b
  have eq : Status.ready = Status.hold := a.symm.trans b
  contradiction

/-- If a No disappears in a real sequence of private transitions, require
evidence of the accepted Yes at the state where it was actually processed. -/
def AcceptedYes (g : Gate n) (i : Fin n) : List (Event n) → Prop
  | [] => False
  | e::es => (Admitted g e ∧ e.principal = some i ∧ e.choice = true) ∨
             AcceptedYes (update g e) i es

theorem no_erasure (g : Gate n) (i : Fin n) (h : g.choices i = false)
    (es : List (Event n)) (noYes : ¬ AcceptedYes g i es) :
    (es.foldl update g).choices i = false := by
  induction es generalizing g with
  | nil => exact h
  | cons e es ih =>
    apply ih
    · cases a : (update g e).choices i
      · rfl
      · have d := (change_iff g e i).mp (by simp [a,h])
        have yes : e.choice = true := by
          cases b : e.choice
          · exact False.elim (d.2.2 (b.trans h.symm))
          · rfl
        exact False.elim (noYes (.inl ⟨d.1,d.2.1,yes⟩))
    · exact fun found => noYes (.inr found)

theorem all_dissenters (g : Gate n) (es : List (Event n))
    (ok : (publishView (es.foldl update g)).status = .ready)
    (i : Fin n) (h : g.choices i = false) : AcceptedYes g i es := by
  apply Classical.byContradiction
  intro no
  have never := no_erasure g i h es no
  have must := (clear_iff _).mp ok i
  simp [never] at must

/-- An earlier authorized Yes cannot undo a subsequent withdrawal. -/
theorem old_yes_after_no (g : Gate n) (i : Fin n) :
    update (update g (self g i false)) (self g i true) = update g (self g i false) := by
  apply stale
  rw [(new_revision g _ (self_allowed g i false)).1]
  change g.rev ≠ g.rev+1
  omega

def trace (g : Gate n) : List (Event n) → List Receipt
  | [] => [publishView g]
  | e::es => publishView g :: trace (update g e) es

theorem equal_meta {g h : Gate n} (s : g.scope = h.scope) (r : g.rev = h.rev)
    (e : Event n) :
    (update g e).scope = (update h e).scope ∧ (update g e).rev = (update h e).rev := by
  have eq : Admitted g e ↔ Admitted h e := by simp [Admitted,s,r]
  by_cases accepted : Admitted g e
  · have a := new_revision g e accepted
    have b := new_revision h e (eq.mp accepted)
    rw [a.1,a.2,b.1,b.2,s,r]
    exact ⟨rfl,rfl⟩
  · have bad : ¬ Admitted h e := fun u => accepted (eq.mpr u)
    rw [invalid_unchanged _ _ accepted, invalid_unchanged _ _ bad]
    exact ⟨s,r⟩

/-- In two possible histories there is a protected No in each. A common
sequence without an accepted reversal by those protected participants yields
the same public transcript, even if other private choices change. -/
theorem private_trace {g h : Gate n} {i j : Fin n} (s : g.scope = h.scope)
    (r : g.rev = h.rev) (left : g.choices i = false) (right : h.choices j = false)
    (es : List (Event n)) (a : ¬ AcceptedYes g i es) (b : ¬ AcceptedYes h j es) :
    trace g es = trace h es := by
  induction es generalizing g h with
  | nil => rw [trace,trace,refused g i left,refused h j right,s,r]
  | cons e es ih =>
    obtain ⟨s',r'⟩ := equal_meta s r e
    have keepL : (update g e).choices i = false := by
      apply no_erasure g i left [e]
      rintro (q|q)
      · exact a (.inl q)
      · exact q
    have keepR : (update h e).choices j = false := by
      apply no_erasure h j right [e]
      rintro (q|q)
      · exact b (.inl q)
      · exact q
    have more := ih s' r' keepL keepR (fun t => a (.inr t)) (fun t => b (.inr t))
    rw [trace,trace,refused g i left,refused h j right,s,r,more]

/-- Even the clear response to the private owner action need not name them. -/
theorem private_lift (s r : Nat) (i j : Fin n) :
    trace (start s r i) [self (start s r i) i true] =
    trace (start s r j) [self (start s r j) j true] := by
  simp only [trace,owner_lifts,public_hold]

/-- A known named update and its public effect leak a membership bit. -/
theorem named_probe (s r : Nat) (owner actor : Fin n) :
    (publishView (update (start s r owner) (self (start s r owner) actor true))).status =
    .ready ↔ owner = actor := by
  by_cases eq : owner = actor
  · subst actor; rw [owner_lifts]; simp
  · rw [another_yes _ _ _ _ eq]
    simp [eq]

/-- Given all but one choice, an exact public outcome reveals the last one. -/
theorem last_voice (g : Gate n) (i : Fin n) (known : ∀ j, j ≠ i → g.choices j = true) :
    (publishView g).status = .ready ↔ g.choices i = true := by
  rw [clear_iff]
  constructor
  · intro yes; exact yes i
  · intro yes j
    by_cases ne : j ≠ i
    · exact known j ne
    · exact (congrArg g.choices (Classical.byContradiction ne)).trans yes

/-- Cardinality lemma reproduced from the local KeepGoing study to keep
this project independent of its number-theory dependencies. -/
theorem labels {a b : Nat} (f : Fin a → Fin b)
    (inj : ∀ i j, f i = f j → i = j) : a ≤ b := by
  have unique : ((List.finRange a).map f).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j h k lt
    rw [List.getElem_map,List.getElem_map]
    intro eq
    have z := congrArg Fin.val (inj _ _ eq)
    rw [List.getElem_finRange,List.getElem_finRange] at z
    change i=j at z
    omega
  have sub : (List.finRange a).map f ⊆ List.finRange b := fun _ _ => List.mem_finRange _
  simpa using unique.length_le_of_subset sub

/-- One current dissenter, no other lookup. A private label must let the
gate answer correctly for every possible next authenticated self-Yes. -/
def PrivateCapacity (n m : Nat) :=
  ∃ (retain : Fin n → Fin m) (release : Fin m → Fin n → Bool),
    ∀ i j, release (retain i) j = true ↔ i = j

theorem label_price (n m : Nat) : PrivateCapacity n m ↔ n ≤ m := by
  constructor
  · rintro ⟨retain,release,h⟩
    apply labels retain
    intro i j same
    have y := (h j j).mpr rfl
    rw [← same] at y
    exact (h i j).mp y
  · intro limit
    refine ⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt limit⟩,
      fun x j => decide (x.val = j.val), ?_⟩
    intro i j
    simp only [decide_eq_true_eq]
    exact ⟨Fin.ext, congrArg Fin.val⟩

theorem seventeen_price : ¬PrivateCapacity 17 (2^4) ∧ PrivateCapacity 17 (2^5) := by
  rw [label_price,label_price]
  decide

/-- The private supplemental label need never be sent in this public view.
The public release rule agrees with the private update for each named input. -/
theorem split_handoff (s r : Nat) :
    ∃ (view : Receipt) (retain : Fin 17 → Fin (2^5)) (unlock : Fin (2^5) → Fin 17 → Bool),
      (∀ i : Fin 17, publishView (start s r i) = view) ∧ view.status = .hold ∧
      ∀ i j, (unlock (retain i) j = true ↔
        (publishView (update (start s r i) (self (start s r i) j true))).status = .ready) := by
  obtain ⟨save,ask,ok⟩ := seventeen_price.2
  exact ⟨⟨s,r,.hold,false⟩,save,ask,public_hold s r,rfl,
    fun i j => (ok i j).trans (named_probe s r i j).symm⟩

/-- The receiver knows the expected scope and revision independently.
A missing or mismatched message loses its meaning, not its obligation.
No names or votes travel on this channel. -/
def absent (s r : Nat) : Receipt := ⟨s,r,.unknown,true⟩

def receive (s r : Nat) : Option Receipt → Receipt
  | none => absent s r
  | some p => if p.scope = s ∧ p.rev = r then p else absent s r

def pass (p : Receipt) (intact : Bool) : Receipt :=
  receive p.scope p.rev (if intact then some p else none)

def relay (p : Receipt) (route : List Bool) := route.foldl pass p

theorem delivery (p : Receipt) (route : List Bool) :
    relay p route = if route.all id then p else absent p.scope p.rev := by
  induction route generalizing p with
  | nil => rfl
  | cons keep rest ih =>
    change relay (pass p keep) rest = _
    rw [ih]
    cases keep
    · simp [pass,receive,absent]
    · simp [pass,receive]

theorem refusal_travels (s r : Nat) (i : Fin n) (route : List Bool) :
    relay (publishView (start s r i)) route =
      if route.all id then ⟨s,r,.hold,false⟩ else absent s r := by
  rw [public_hold,delivery]

theorem release_travels (s r : Nat) (i : Fin n) (route : List Bool) :
    relay (publishView (update (start s r i) (self (start s r i) i true))) route =
      if route.all id then ⟨s,r+1,.ready,false⟩ else absent s (r+1) := by
  rw [owner_lifts,delivery]

theorem withdrawal_travels (g : Gate n) (i : Fin n) (route : List Bool) :
    relay (publishView (update g (self g i false))) route =
      if route.all id then ⟨g.scope,g.rev+1,.hold,false⟩ else absent g.scope (g.rev+1) := by
  rw [owner_withdraws,delivery]

theorem broken_route (p : Receipt) (route : List Bool) (gap : false ∈ route) :
    relay p route = absent p.scope p.rev := by
  have broken : route.all id = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have q := List.all_eq_true.mp h false gap
    contradiction
  rw [delivery,broken]
  rfl

theorem silence_persists (s r : Nat) (route : List Bool) :
    relay (absent s r) route = absent s r := by
  rw [delivery]; split <;> rfl

theorem stale_receipt (g : Gate n) (i : Fin n) :
    let fresh := update g (self g i false)
    receive fresh.scope fresh.rev (some (publishView g)) = absent g.scope (g.rev+1) := by
  have info := new_revision _ _ (self_allowed g i false)
  dsimp only
  rw [info.1, info.2]
  simp [receive, publishView]

theorem different_use (p : Receipt) (s : Nat) (other : p.scope ≠ s) :
    receive s p.rev (some p) = absent s p.rev := by simp [receive,other]

/-- In a run with no corruption, even a lost message can never turn the
original No into a ready verdict. -/
theorem no_to_ready_impossible (s r : Nat) (i : Fin n) (route : List Bool) :
    (relay (publishView (start s r i)) route).status ≠ .ready := by
  rw [refusal_travels]
  split <;> simp [absent]

/-- The missing receipt cannot recover whether this revision held or
cleared, even when the expected scope and revision are supplied correctly. -/
theorem lost_meaning (s r : Nat) (route : List Bool) (lost : false ∈ route) :
    ¬ ∃ recover : Receipt → Status, ∀ z : Status,
      recover (relay ⟨s,r,z,false⟩ route) = z := by
  rintro ⟨recover,h⟩
  have a := h .hold
  have b := h .ready
  rw [broken_route _ _ lost] at a b
  exact Status.noConfusion (a.symm.trans b)

end Chair

#print axioms Chair.change_iff
#print axioms Chair.all_dissenters
#print axioms Chair.private_trace
#print axioms Chair.private_lift
#print axioms Chair.public_alone_fails
#print axioms Chair.split_handoff
#print axioms Chair.no_to_ready_impossible
#print axioms Chair.lost_meaning
