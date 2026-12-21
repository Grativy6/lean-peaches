import Selection

/- Test an arbitrary full-sample event on seventeen-label histories.
   A short list of guaranteed Yes or No cells can already put the
   reading outside the comparison band. -/
namespace Pressure
open Pascal Readings
abbrev Label := Fin 17
abbrev Event := Point → Bool

def event (a : Label) (p : Event) (b : Bool) :=
  tally 16 fun w => if p (Arrival.since a w, Events.changes a w)=b then 1 else 0

theorem add (n : Nat) (f g : List Label → Nat) :
    tally n (fun w => f w + g w)=tally n f+tally n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,tally,← Counts.plus]
    apply congrArg Counts.total
    funext x
    exact ih (fun w => f (x::w)) (fun w => g (x::w))

theorem partition (a : Label) (p : Event) :
    event a p true + event a p false = 17^16 := by
  rw [event,event,← add]
  apply Eq.trans _ (show tally (k:=17) 16 (fun _ => 1)=17^16 by rw [Pascal.all,Nat.mul_one])
  apply Pascal.ext
  intro w _
  cases p (Arrival.since a w,Events.changes a w) <;> rfl

def weight : List Point → Nat
  | [] => 0
  | (r,f)::xs =>
    (if r=0 then 1 else choose (r-1) (f-1)*16^f) + weight xs

def ok (xs : List Point) : Bool := xs.all Selection.valid && decide xs.Nodup

def listed (a : Label) (xs : List Point) :=
  tally 16 fun w => if (Arrival.since a w,Events.changes a w) ∈ xs then 1 else 0

theorem valid_sum (a : Label) {xs} (h : ok xs=true) : listed a xs=weight xs := by
  induction xs with
  | nil => simp [listed,weight,Pascal.all]
  | cons x xs ih =>
    obtain ⟨⟨valid,tail⟩,fresh,rest⟩ := (show
      (Selection.valid x=true ∧ xs.all Selection.valid=true) ∧ x∉xs ∧ xs.Nodup by
        simpa [ok,List.nodup_cons] using h)
    obtain ⟨r,f⟩ := x
    have e : listed a ((r,f)::xs)=Weights.atPoint a 16 r f + listed a xs := by
      rw [listed,Weights.atPoint,listed,← add]
      apply Pascal.ext
      intro w _
      by_cases u : Arrival.since a w=r ∧ Events.changes a w=f
      · simp [u.1,u.2,fresh]
      simp [u]
    rw [e,ih (by simp [ok,tail,rest]),weight]
    apply congrArg (· + weight xs)
    have v := of_decide_eq_true valid
    change r≤16 ∧ f≤r ∧ (f=0 → r=0) at v
    cases r with
    | zero =>
      rw [show f=0 by omega,Weights.quiet]
      rfl
    | succ r =>
      cases f with
      | zero => omega
      | succ f =>
        rw [Weights.formula a v.1]
        simp

theorem dominated {n} {f g : List Label → Nat} (h : ∀ x, f x ≤ g x) :
    tally n f ≤ tally n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [tally,tally]
    exact Counts.le (fun i => ih (f:=fun w => f (i::w)) (g:=fun w => g (i::w)) (fun w => h _))

theorem lower {xs : List Point} (a : Label) (h : ok xs=true)
    {p : Event} {b} (forced : ∀ i ∈ xs, p i=b) :
    weight xs ≤ event a p b := by
  rw [← valid_sum a h]
  apply dominated
  intro w
  by_cases l : (Arrival.since a w,Events.changes a w) ∈ xs
  · simp [l,forced _ l]
  simp [l]

def exceeds (b : Bool) (xs : List Point) :=
  if b then decide (35999198 * 17^16 < 1000000000*weight xs)
  else decide (1000000000 * 17^16 < 1000000000*weight xs + 35999156*17^16)

theorem outside {xs : List Point} {p : Event} {b : Bool} (a : Label) (h : ok xs=true)
    (forced : ∀ i ∈ xs, p i=b) (e : exceeds b xs=true) :
    ¬ CompareTail.hit (event a p true) (17^16) := by
  have l := lower a h forced
  have u := partition a p
  unfold CompareTail.hit
  cases b <;> simp only [exceeds,ite_true,Bool.false_eq_true,ite_false,decide_eq_true_eq] at e <;> omega

end Pressure
