import CompleteTable

/-! Determine a whole policy by recording only selected grants.
    All comparisons of input sets use the n declared positions. -/
namespace Keep
open CompleteTable Retired RunNames

def sameView (n : Nat) (x y : Seen) := decide (gap n x y + gap n y x = 0)
def different (n : Nat) (x y : Seen) := sameView n x y = false
def edited (n : Nat) (a : Rule) (x : Seen) (v : Nat) : Rule :=
  fun y => if sameView n x y then v else a y
def touched (n : Nat) (l : Ledger) (x : Seen) := l.any (fun row => sameView n x row.1)
def double (x : Nat) := x + x
def either (p q : Prop) := p ∨ q
def someN (p : Nat → Prop) := ∃ n, p n

def Allowed : Nat → Rule → Prop :=
fun n a => someRule (fun b => Ready n a b)

def Height : Nat → Rule → Seen → Nat :=
fun n a x => addN (subN n (count n x)) (double (a x))

def CanChange : Nat → Rule → Seen → Prop :=
fun n a x => someRule (fun g =>
  both (Allowed n g) (both (neN (g x) (a x))
    (allSeen (fun y => implies (different n x y) (eqN (g y) (a y))))))

def OneStep : Nat → Rule → Seen → Prop :=
fun n a x => someN (fun v =>
  both (either (eqN (successor v) (a x)) (eqN (successor (a x)) v))
    (Allowed n (edited n a x v)))

def KeepAll : Nat → Ledger → Rule → Prop :=
fun n l a => allSeen (fun x => implies (CanChange n a x) (eqB (touched n l x) lit))

def Recognize : Nat → Ledger → Rule → Prop :=
fun n l a => allRule (fun g => implies (Completion n l g)
  (allSeen (fun x => eqN (a x) (g x))))

def HeightLaw : Prop :=
allN (fun n => allRule (fun a => implies (Allowed n a)
  (allSeen (fun x => allSeen (fun y => implies (different n x y)
    (implies (eqN (a y) (addN (a x) (gap n y x))) (ltN (Height n a x) (Height n a y))))))))

def UnitLaw : Prop :=
allN (fun n => allRule (fun a => implies (Allowed n a)
  (allSeen (fun x => iffP (CanChange n a x) (OneStep n a x)))))

def KeyLaw : Prop :=
allN (fun n => allRule (fun a => allRule (fun g => implies (Allowed n a)
  (implies (Allowed n g) (implies
    (allSeen (fun x => implies (OneStep n a x) (eqN (a x) (g x))))
    (allSeen (fun y => eqN (a y) (g y))))))))

def ExactLaw : Prop :=
allN (fun n => allLedger (fun l => allRule (fun a =>
  implies (Completion n l a) (iffP (Recognize n l a) (KeepAll n l a)))))

def BlankLaw : Prop :=
allN (fun n => allRule (fun a => implies (Allowed n a) (deny (CanChange n a empty))))

def FlexibleLaw : Prop :=
both (CanChange two (Reserve two one) (singleton zero))
     (CanChange two (Reserve two one) firstTwo)

private theorem self (n : Nat) (x : Seen) : sameView n x x = true := by
  have e : gap n x x = 0 := by
    unfold gap
    induction n with
    | zero => rfl
    | succ n ih => rw [count,ih];simp
  simp [sameView,e]

private theorem zero {n : Nat} {x y : Seen} (h : sameView n x y = true) :
    gap n x y=0 ∧ gap n y x=0 := by
  unfold sameView at h
  have e := of_decide_eq_true h
  omega

private theorem stable {n : Nat} {a : Rule} (h : Allowed n a) {x y : Seen}
    (p : sameView n x y=true) : a x=a y := by
  have d := ((rule_law n a).mp h).2
  have u := d x y
  have v := d y x
  obtain ⟨k,l⟩ := zero p
  unfold leN addN at u v
  omega

private theorem count_le (n : Nat) (x : Seen) : count n x≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [count];split <;> omega

private theorem income {n : Nat} {a : Rule} (h : Allowed n a) (x : Seen) : a x≤count n x := by
  obtain ⟨b,t⟩ := h
  have k : a x+b x=count n x := t.1 x
  omega

private theorem distance (n : Nat) (x y : Seen) : count n x + gap n y x = count n y + gap n x y := by
  unfold gap
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,count,count]
    cases u : x n <;> cases v : y n <;> simp [u,v] at * <;> omega

theorem height_law : HeightLaw := by
  intro n a _ x y p e
  have h := distance n x y
  have l := count_le n x
  have u := count_le n y
  have w : gap n x y + gap n y x ≠ 0 := by
    intro k
    have bad : sameView n x y=true := decide_eq_true k
    exact Bool.noConfusion (bad.symm.trans p)
  unfold ltN Height addN subN double
  unfold eqN addN at e
  omega

private theorem edit {n : Nat} {a : Rule} {x : Seen} {v : Nat}
    (h : Allowed n a) (root : different n x empty)
    (ok : ∀y, different n x y → v ≤ a y + gap n x y ∧ a y ≤ v + gap n y x) :
    Allowed n (edited n a x v) := by
  obtain ⟨base,d⟩ := (rule_law n a).mp h
  apply (rule_law _ _).mpr
  refine ⟨?_,?_⟩
  · unfold edited
    rw [show sameView n x empty=false from root]
    exact base
  intro y z
  unfold leN addN edited
  cases b : sameView n x y <;> cases c : sameView n x z
  · exact d _ _
  · have e := (ok y b).2
    have k : gap n y x ≤ gap n y z + gap n z x := triangle_law _ _ _ _
    have u := zero c
    simp;omega
  · have e := (ok z c).1
    have k : gap n x z ≤ gap n x y + gap n y z := triangle_law _ _ _ _
    have u := zero b
    simp;omega
  · simp

theorem unit_law : UnitLaw := by
  intro n a h x
  constructor
  · rintro ⟨g,good,ne,same⟩
    have root : different n x empty := by
      cases t : sameView n x empty
      · exact t
      · have e := (stable good t).trans (Eq.trans ((rule_law n g).mp good).1
          (Eq.trans (Eq.symm ((rule_law n a).mp h).1) (stable h t).symm))
        exact (ne e).elim
    have side (y : Seen) (z : different n x y) :
        a x ≤ a y+gap n x y ∧ a y ≤ a x+gap n y x ∧
        g x ≤ a y+gap n x y ∧ a y ≤ g x+gap n y x := by
      have d := ((rule_law n a).mp h).2
      have u := ((rule_law n g).mp good).2
      have q : a y = g y := Eq.symm (same _ z)
      exact ⟨d _ _,d _ _,by rw [q]; exact u x y,by rw [q];exact u y x⟩
    unfold neN at ne
    by_cases r : g x<a x
    · refine ⟨a x-1,.inl (by unfold eqN successor;omega),edit h root ?_⟩
      intro y z
      have := side y z
      omega
    · refine ⟨a x+1,.inr rfl,edit h root ?_⟩
      intro y z
      have := side y z
      omega
  · rintro ⟨v,e,r⟩
    refine ⟨_,r,?_,?_⟩
    · unfold edited neN
      rw [self]
      unfold either eqN successor at e
      simp;omega
    · intro y h
      unfold edited
      rw [show sameView n x y=false from h]
      rfl

private theorem root_diff {n : Nat} {a g : Rule} {x : Seen}
    (h : Allowed n a) (u : Allowed n g) (diff : a x ≠ g x) : different n x empty := by
  cases p : sameView n x empty
  · exact p
  · exact (diff ((stable h p).trans (Eq.trans ((rule_law n a).mp h).1
      (Eq.trans (Eq.symm ((rule_law n g).mp u).1) (stable u p).symm)))).elim

private theorem reverse {n : Nat} {x y : Seen} (p : different n x y) : different n y x := by
  unfold different sameView at *
  rw [Nat.add_comm]
  exact p

private theorem height_bound {n : Nat} {a : Rule} (h : Allowed n a) (x : Seen) :
    Height n a x ≤ n+n := by
  have u := income h x
  have z := count_le n x
  unfold Height addN subN double
  omega

theorem key_law : KeyLaw := by
  intro n a g h u fixed
  have d (x y : Seen) : a x ≤ a y+gap n x y := ((rule_law n a).mp h).2 x y
  have t (x y : Seen) : g x ≤ g y+gap n x y := ((rule_law n g).mp u).2 x y
  have first (m : Nat) (x : Seen) (bound : n+n < Height n a x + m) : a x ≤ g x := by
    induction m generalizing x with
    | zero => have := height_bound h x; omega
    | succ m ih =>
      by_cases e : a x ≤ g x
      · exact e
      have step : OneStep n a x := by
        refine ⟨a x-1,.inl (by unfold eqN successor;omega),
          edit h (root_diff h u (by omega)) ?_⟩
        intro y sep
        have l := d x y
        have r := d y x
        refine ⟨by omega,?_⟩
        by_cases eq : a y=a x+gap n y x
        · have v : Height n a x < Height n a y := height_law n a h x y sep eq
          have s := t y x
          have z := ih y (by omega)
          omega
        · omega
      have f : a x=g x := fixed x step
      omega
  have second (m : Nat) (x : Seen) (bound : Height n a x < m) : g x ≤ a x := by
    induction m generalizing x with
    | zero => have := height_bound h x; omega
    | succ m ih =>
      by_cases e : g x ≤ a x
      · exact e
      have step : OneStep n a x := by
        refine ⟨a x+1,.inr rfl,edit h (root_diff h u (by omega)) ?_⟩
        intro y sep
        have l := d x y
        have r := d y x
        refine ⟨?_,by omega⟩
        by_cases eq : a x=a y+gap n x y
        · have v : Height n a y < Height n a x := height_law n a h y x (reverse sep) eq
          have s := t x y
          have z := ih y (by omega)
          omega
        · omega
      have f : a x=g x := fixed x step
      omega
  intro x
  exact Nat.le_antisymm (first (n+n+1) x (by omega)) (second (n+n+1) x (Nat.lt_succ_of_le (height_bound h x)))

private theorem hit (n : Nat) (l : Ledger) (x : Seen) :
    touched n l x=true ↔ ∃ y v, has l y v ∧ sameView n x y=true := by
  unfold touched
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨y,v⟩,e,t⟩
    exact ⟨y,v,e,t⟩
  · rintro ⟨y,v,e,t⟩
    exact ⟨(y,v),e,t⟩

theorem exact_law : ExactLaw := by
  intro n l a c
  constructor
  · intro unique x adjustable
    obtain ⟨g,u,changed,same⟩ := adjustable
    cases h : touched n l x with
    | true => rfl
    | false =>
      have f : FitsTable l g := by
        intro y v e
        have t : different n x y := by
          cases eq : sameView n x y with
          | false => exact eq
          | true =>
            have w := (hit n l x).mpr ⟨y,v,e,eq⟩
            rw [h] at w
            cases w
        exact Eq.trans (same y t) (c.1 y v e)
      exact (changed (Eq.symm (unique g ⟨f,u⟩ x))).elim
  · intro keeps g d
    apply key_law n a g c.2 d.2
    intro x t
    obtain ⟨y,v,e,w⟩ := (hit _ _ _).mp (keeps x ((unit_law _ _ c.2 x).mpr t))
    exact (stable c.2 w).trans (Eq.trans (c.1 y v e)
      (Eq.trans (Eq.symm (d.1 y v e)) (stable d.2 w).symm))

theorem blank_law : BlankLaw := by
  rintro n a h ⟨g,t,e,_⟩
  exact e (Eq.trans ((rule_law n g).mp t).1 (Eq.symm ((rule_law n a).mp h).1))

theorem flexible_law : FlexibleLaw := by
  constructor
  · refine ⟨Named two (singleton one),⟨_,named_law _ _⟩,?_,?_⟩
    · exact (show 0 ≠ 1 by decide)
    · intro x t
      unfold different sameView gap at t
      unfold eqN Named Reserve least
      cases a : x 0 <;> cases b : x 1 <;>
        simp [two,one,RunNames.zero,Meet,andB,count,a,b,Retired.singleton] at t ⊢
  · refine ⟨Named two firstTwo,⟨_,named_law _ _⟩,?_,?_⟩
    · exact (show 2 ≠ 1 by decide)
    · intro x t
      unfold different sameView gap at t
      unfold eqN Named Reserve least
      cases a : x 0 <;> cases b : x 1 <;>
        simp [two,one,Meet,andB,count,a,b,firstTwo] at t ⊢

end Keep
