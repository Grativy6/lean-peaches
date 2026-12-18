import Erasure

/- Reassign the private identities consistently over the whole history.
Public observers see only receipts. No event names, traffic metadata,
seat addresses, counts, or access to private transition queries. -/
namespace Chair.Privacy
variable {n : Nat}

structure Relabel (n : Nat) where
  f : Fin n → Fin n
  inv : Fin n → Fin n
  back : ∀ i, inv (f i) = i
  forth : ∀ i, f (inv i) = i

def switch (i j x : Fin n) := if x = i then j else if x = j then i else x

theorem twice (i j x : Fin n) : switch i j (switch i j x) = x := by
  by_cases eq : i=j
  · subst j; by_cases e : x=i <;> simp [switch,e]
  by_cases xi : x=i
  · subst x; simp [switch,Ne.symm eq]
  by_cases xj : x=j
  · subst x; simp [switch,Ne.symm eq]
  simp [switch,xi,xj]

def exchange (i j : Fin n) : Relabel n :=
  ⟨switch i j,switch i j,twice i j,twice i j⟩

def move (p : Relabel n) (g : Gate n) : Gate n :=
  {g with choices := fun i => g.choices (p.inv i)}

def moveEvent (p : Relabel n) (e : Event n) : Event n :=
  {e with principal := e.principal.map p.f, target := p.f e.target}

theorem eq_iff (p : Relabel n) (i j : Fin n) : p.f i = p.f j ↔ i=j := by
  constructor
  · intro e; have h := congrArg p.inv e; simpa [p.back] using h
  · exact congrArg p.f

theorem origin (p : Relabel n) (a : Option (Fin n)) (i : Fin n) :
    a.map p.f = some (p.f i) ↔ a = some i := by
  cases a <;> simp [eq_iff]

theorem admissible (p : Relabel n) (g : Gate n) (e : Event n) :
    Admitted (move p g) (moveEvent p e) ↔ Admitted g e := by
  simp only [Admitted,move,moveEvent,origin]

theorem unchanged (p : Relabel n) (g : Gate n) : publishView (move p g) = publishView g := by
  have agree : (∀ i, g.choices (p.inv i) = true) ↔ ∀ i, g.choices i = true := by
    constructor
    · intro h i
      simpa [p.back] using h (p.f i)
    · exact fun h i => h (p.inv i)
  have same : unanimous (move p g).choices = unanimous g.choices := by
    by_cases h : ∀ i, g.choices i = true
    · have k := agree.mpr h
      simp [unanimous,move,k,h]
    · have k := mt agree.mp h
      simp [unanimous,move,k,h]
  unfold publishView
  rw [same]
  rfl

theorem update_commutes (p : Relabel n) (g : Gate n) (e : Event n) :
    update (move p g) (moveEvent p e) = move p (update g e) := by
  by_cases yes : Admitted g e
  · rw [update,ite_eq_left ((admissible p g e).mpr yes),update,ite_eq_left yes]
    have h : ∀ j, (if j = p.f e.target then e.choice else g.choices (p.inv j)) =
        (if p.inv j = e.target then e.choice else g.choices (p.inv j)) := by
      intro j
      have eq : (p.inv j = e.target) ↔ j = p.f e.target := by
        rw [← eq_iff p, p.forth]
      simp only [eq]
    exact congrArg (fun v => Gate.mk g.scope (g.rev+1) v g.roster) (funext h)
  · rw [invalid_unchanged _ _ (mt (admissible p g e).mp yes),invalid_unchanged g e yes]

/-- Any finite private history may be renamed. This includes successive
withdrawals, approvals, old revisions and attempts to speak for others. -/
theorem transcript (p : Relabel n) (g : Gate n) (events : List (Event n)) :
    trace (move p g) (events.map (moveEvent p)) = trace g events := by
  induction events generalizing g with
  | nil => simp [trace,unchanged]
  | cons e es ih =>
    rw [List.map_cons,trace,trace,unchanged,update_commutes,ih]

theorem exchange_owner (s r : Nat) (i j : Fin n) :
    move (exchange i j) (start s r i) = start s r j := by
  have eq : (fun x => onlyNo i (switch i j x)) = onlyNo j := by
    funext x
    have k : switch i j x = i ↔ x = j := by
      constructor
      · intro h
        have u := congrArg (switch i j) h
        rw [twice] at u
        simpa [switch] using u
      · rintro rfl; simp [switch]
    simp [onlyNo,k]
  exact congrArg (fun v => Gate.mk s r v (Nat.zero_lt_of_lt i.isLt)) eq

theorem either_history (s r : Nat) (i j : Fin n) (events : List (Event n)) :
    trace (start s r j) (events.map (moveEvent (exchange i j))) = trace (start s r i) events := by
  have u := transcript (exchange i j) (start s r i) events
  rw [exchange_owner] at u
  exact u

end Chair.Privacy
#print axioms Chair.Privacy.transcript
#print axioms Chair.Privacy.either_history
