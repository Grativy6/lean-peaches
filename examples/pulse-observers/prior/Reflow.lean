import Skip

/- Scaled integer interval evaluation. Recompute raw input on every
   pulse, including immediately after a skip. For a partial release
   the outgoing level is 25 t - 24 u + z, decreasing in the input. -/
noncomputable section
namespace Reflow
open Travel Drain Tubes Cross Leaky Bucket Skip

def nominal (k : ℕ) (t : ℕ → ℝ) := ∀ i, |t i - 1| ≤ rate k
def errors (d : ℕ) (z : ℕ → ℝ) := ∀ i, |z i| ≤ rate d

def route (m : Mask) (i : ℕ) :=
  if off m i then Mode.dry else mode m i

def base (b : Mode) (_h : ℕ) (u : Box) : ℕ :=
  match b with
  | .dry => u.l
  | .full => u.l
  | .slope => 25*S

def debt (b : Mode) (h d : ℕ) (u : Box) : ℕ :=
  match b with
  | .dry => 0
  | .full => S+d
  | .slope => 25*h+24*u.u+d

def next (b : Mode) (h d : ℕ) (u : Box) : Box :=
  ⟨base b h u - debt b h d u,match b with
    | .dry => u.u
    | .full => u.u+d-S
    | .slope => 25*(S+h)+d-24*u.l⟩

def supported (m : Mask) (i h d : ℕ) (u : Box) : Bool :=
  safeBox m i u && decide (debt (route m i) h d u ≤ base (route m i) h u)

def evolve (b : Mode) (t z u : ℝ) := act b t u + (if b = .dry then 0 else z)

theorem form {m : Mask} {i : ℕ} {t z u : ℝ} (p : regionOK m i t z u) :
    after m i t z u = evolve (route m i) t z u := by
  by_cases e : off m i = true
  · simp [after,route,e,evolve,act]
  have r := behavior (p.1 (Bool.eq_false_iff.mpr e))
  rw [after,ite_eq_right e,route,ite_eq_right e,r.2,evolve,Wake.kick]
  by_cases a : mode m i = .dry
  · rw [ite_eq_right (fun h => (r.1.mp h) a),ite_eq_left a]
  · rw [ite_eq_left (r.1.mpr a),ite_eq_right a]

theorem scaled {a : ℝ} {k : ℕ} (l : |a| ≤ rate k) :
    -(k:ℝ) ≤ S*a ∧ S*a ≤ k := by
  have h := (le_div_iff₀ scale_pos).mp l
  have t : |(S:ℝ)*a| ≤ k := by rw [abs_mul,abs_of_pos scale_pos,mul_comm];exact h
  exact abs_le.mp t

theorem advance {h d : ℕ} {u t z : ℝ} {x : Box} {b : Mode}
    (l : debt b h d x ≤ base b h x) (p : holds x u)
    (ht : |t-1| ≤ rate h) (hz : |z| ≤ rate d) :
    holds (next b h d x) (evolve b t z u) := by
  obtain ⟨a,c⟩ := scaled ht
  obtain ⟨e,f⟩ := scaled hz
  obtain ⟨j,k⟩ := p
  have g : x.l ≤ x.u := by exact_mod_cast j.trans k
  cases b with
  | dry => simp [next,evolve,act,base,debt,holds,j,k]
  | full =>
    have q : S+d ≤ x.l := l
    have w : S ≤ x.u+d := by omega
    simp only [evolve,act,next,base,debt,holds,reduceCtorEq,ite_false]
    rw [Nat.cast_sub q,Nat.cast_sub w]
    push_cast
    constructor <;> linarith
  | slope =>
    have q : 25*h+24*x.u+d ≤ 25*S := l
    have w : 24*x.l ≤ 25*(S+h)+d := by omega
    simp only [evolve,act,next,base,debt,holds,reduceCtorEq,ite_false]
    rw [Nat.cast_sub q,Nat.cast_sub w]
    push_cast
    constructor <;> linarith

def check (m : Mask) (h d f : ℕ) (endBox : Box) : ℕ → ℕ → Box → Bool
  | 0, _, x => decide (endBox.l ≤ x.l) && decide (x.u ≤ endBox.u)
  | n+1,i,x =>
    let u := raw splitRate f x
    supported m i h d u && check m h d f endBox n (i+1) (next (route m i) h d u)

def validStep (m : Mask) (f : ℝ) (t z : ℕ → ℝ) (i : ℕ) :=
  regionOK m i (t i) (z i) (rawLevel m f t z i) ∧ 0 ≤ Skip.level m f t z (i+1)

theorem rate_le {x y : ℕ} (h : x ≤ y) : rate x ≤ rate y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

theorem sound {m : Mask} {n i h d p : ℕ} {x y : Box} {t z : ℕ → ℝ} {f : ℝ}
    (h1 : h ≤ 1000) (d1 : d ≤ 500) (ht : nominal h t) (hz : errors d z)
    (hf : (p:ℝ) ≤ S*f ∧ S*f ≤ (p:ℝ)+1)
    (cert : check m h d p y n i x = true) (start : holds x (Skip.level m f t z i)) :
    (∀ j, i ≤ j → j < i+n → validStep m f t z j) ∧
    holds y (Skip.level m f t z (i+n)) := by
  induction n generalizing i x with
  | zero =>
    obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp cert
    have a : (y.l:ℝ) ≤ x.l := by exact_mod_cast of_decide_eq_true l
    have b : (x.u:ℝ) ≤ y.u := by exact_mod_cast of_decide_eq_true u
    exact ⟨fun j lo hi => by omega,a.trans start.1,start.2.trans b⟩
  | succ n ih =>
    obtain ⟨q,r⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨s,k⟩ := Bool.and_eq_true_iff.mp q
    have inputBox : holds (raw splitRate p x) (rawLevel m f t z i) := raw_ok hf start
    have legal := active s inputBox ((ht i).trans (rate_le h1)) ((hz i).trans (rate_le d1))
    have out := advance (of_decide_eq_true k) inputBox (ht i) (hz i)
    rw [← form legal] at out
    have pass : holds (next (route m i) h d (raw splitRate p x)) (Skip.level m f t z (i+1)) := out
    obtain ⟨steps,endpoint⟩ := ih r pass
    rw [show i+n.succ=i+1+n by omega]
    refine ⟨?_,endpoint⟩
    intro j lo hi
    rcases lo.eq_or_lt with eq|lt
    · subst j
      exact ⟨legal,nonneg_of_mul_nonneg_right
        (le_trans (Nat.cast_nonneg _) pass.1) scale_pos⟩
    · exact steps j lt hi

end Reflow
