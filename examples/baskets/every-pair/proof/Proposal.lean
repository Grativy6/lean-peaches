def strict (m : Nat) (r : View) :=
  allTests m (fun i => decide (r i<m) &&
    allTests m (fun j => !(sameN (r i) (r j)) || sameN i j))
private theorem is_order {m : Nat} {r : View} (ok : strict m r=true) : Order m r := by
  have both' := (allTests_iff _ _).mp ok
  constructor
  · intro i hi
    exact show r i<m from of_decide_eq_true ((Bool.and_eq_true _ _).mp (both' i hi)).1
  · intro i j hi hj e
    have v := (allTests_iff _ _).mp ((Bool.and_eq_true _ _).mp (both' i hi)).2 j hj
    change r i=r j at e
    simpa [sameN,e,eqN] using v


def obey (m : Nat) (x : Menu) (r : View) :=
  allTests m fun i => allTests m fun j => !x i j || decide (r j<r i)
def meets (t k m : Nat) (d : Menu) (f : Mark) (r : View) :=
  allTests m fun i => Trace t k m d r m i == f i
def Proposal (t k m : Nat) (d : Menu) (f : Mark) (r : View) (pairs final : Bool) :=
  Order m r ∧ (pairs=true ↔ PassesPairs t k m d f r) ∧ (final=true ↔ Ends t k m d r f)

theorem proposal {t k m : Nat} {d : Menu} {f : Mark} {x : Menu} {good : Bool}
    (cert : Report t k m d f x good) (r : View) (pairs final : Bool)
    (order : strict m r=true) (first : obey m x r=pairs) (last : meets t k m d f r=final) :
    Proposal t k m d f r pairs final := by
  refine ⟨is_order order,?_,?_⟩
  · rw [← first]
    unfold obey
    rw [allTests_iff]
    constructor
    · intro all i j hi hj needed
      have hold := (allTests_iff _ _).mp (all i hi) j hj
      have on := (cert.2.1 i j hi hj).mpr needed
      simpa [on,ltN] using hold
    · intro pass i hi
      apply (allTests_iff _ _).mpr
      intro j hj
      cases u : x i j with
      | false => rfl
      | true =>
        have h : r j<r i := pass i j hi hj ((cert.2.1 i j hi hj).mp u)
        simp [h]
  · rw [← last]
    unfold meets
    rw [allTests_iff]
    constructor
    · exact fun all i hi => eq_of_beq (all i hi)
    · intro finish i hi
      have v : Trace t k m d r m i=f i := finish i hi
      simp [v]
