import Live

/-!
# The pitch and the weld

A person may have both capacities. A record may have multiple explanations.
A causal switch compares two potential votes at the same decision point.
An earlier vote or a second judge has no automatic right to stand in for
that missing control.
-/
namespace Peaches.Hearing

/-- A record can have many origins. No probability measure or independence
    assumption is needed for the separation theorem. -/
def Identifies {W R V : Type} (produces : W → R → Prop) (target : W → V) : Prop :=
  ∃ decode : R → Option V, ∀ w r, produces w r → decode r = some (target w)

theorem separation_iff {W R V : Type} (produces : W → R → Prop) (target : W → V) :
    Identifies produces target ↔
    ∀ x y r, produces x r → produces y r → target x = target y := by
  constructor
  · rintro ⟨d, readBack⟩ x y r hx hy
    exact Option.some.inj ((readBack x r hx).symm.trans (readBack y r hy))
  · intro same
    classical
    let d := fun r => if h : ∃ w, produces w r then some (target (Classical.choose h)) else none
    refine ⟨d, fun w r hw => ?_⟩
    have h : ∃ v, produces v r := ⟨w, hw⟩
    dsimp [d]
    rw [dite_eq_left h]
    exact congrArg some (same _ _ r (Classical.choose_spec h) hw)

structure Audience where
  silent : Bool
  pitch : Bool

def Won (v : Audience) : Bool := !v.silent && v.pitch

/-- Without structural restrictions, a yes after the pitch never forces a
    switch. A no after it rules out this direction of influence. -/
theorem heard_only (z : Bool) :
    (∀ x y : Audience, x.pitch = z → y.pitch = z → Won x = Won y) ↔ z = false := by
  constructor
  · intro agree
    have h := agree ⟨false,z⟩ ⟨true,z⟩ rfl rfl
    simpa [Won] using h
  · rintro rfl x y hx hy
    simp [Won,hx,hy]

/-- A complete record of the pitch and an earlier rejection can coexist
    with either causal answer, even under monotonicity. -/
theorem same_speech {T : Type} (speech : T) :
    ∃ x y : Audience, (speech, false, x.pitch) = (speech, false, y.pitch) ∧
      (x.silent = true → x.pitch = true) ∧ (y.silent = true → y.pitch = true) ∧
      Won x = true ∧ Won y = false :=
  ⟨⟨false,true⟩, ⟨true,true⟩, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

structure Ballots where
  silent : Option Bool
  pitch : Option Bool

def agrees (o : Option Bool) (v : Bool) : Prop := o = none ∨ o = some v

def Accepts (r : Ballots) (v : Audience) : Prop :=
  agrees r.silent v.silent ∧ agrees r.pitch v.pitch

def SettlesVote (r : Ballots) : Prop :=
  r.silent = some true ∨ r.pitch = some false ∨
    (r.silent = some false ∧ r.pitch = some true)

theorem vote_live (r : Ballots) : ∃ v, Accepts r v := by
  obtain ⟨c,p⟩ := r
  exact ⟨⟨c.getD false, p.getD false⟩, by cases c <;> cases p <;> simp [Accepts,agrees]⟩

theorem vote_iff (r : Ballots) :
    (∀ x y, Accepts r x → Accepts r y → Won x = Won y) ↔ SettlesVote r := by
  constructor
  · intro h
    by_cases c : r.silent = some true
    · exact Or.inl c
    by_cases p : r.pitch = some false
    · exact Or.inr (Or.inl p)
    have hc : agrees r.silent false := by
      unfold agrees
      cases eq : r.silent with
      | none => exact Or.inl rfl
      | some b => cases b with
        | false => exact Or.inr rfl
        | true => exact (c eq).elim
    have hp : agrees r.pitch true := by
      unfold agrees
      cases eq : r.pitch with
      | none => exact Or.inl rfl
      | some b => cases b with
        | true => exact Or.inr rfl
        | false => exact (p eq).elim
    have yes : Accepts r ⟨false,true⟩ := ⟨hc,hp⟩
    refine Or.inr (Or.inr ⟨hc.resolve_left ?_, hp.resolve_left ?_⟩)
    · intro blind
      exact Bool.noConfusion (h _ ⟨true,true⟩ yes ⟨Or.inl blind,hp⟩)
    · intro blind
      exact Bool.noConfusion (h _ ⟨false,false⟩ yes ⟨hc,Or.inl blind⟩)
  · intro settled x y hx hy
    rcases settled with c | p | ⟨c,p⟩ <;>
      simp_all [Accepts, agrees, Won] <;> grind

end Peaches.Hearing
