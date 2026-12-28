import TheOtherBit
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace EndShare
open OtherBit

def allR (p : ℝ → Prop) := ∀ x, p x
def allSend (p : (ℝ → Bool) → Prop) := ∀ s, p s
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def implies (p q : Prop) := p → q
def deny (p : Prop) := ¬p
def leR (a b : ℝ) := a ≤ b
def ltR (a b : ℝ) := a < b
def eqR (a b : ℝ) := a = b
def eqB (a b : Bool) := a=b
def zero := (0 : ℝ)
def one := (1 : ℝ)
def ref := (26 : ℝ)
def tick (r : ℝ) := 0<r ∧ 2*r^240=1
def limit (r : ℝ) := cut r
def valid (a : ℝ) := OtherBit.Valid a
def strict (r a : ℝ) := OtherBit.Strict r a
def lower60 (r a : ℝ) := Lower r a slow fast
def lower150 (r a : ℝ) := Lower r a fast slow
def tied (r a : ℝ) := Tied r a
def works (r : ℝ) (send : ℝ → Bool) := Works r (Strict r) send
def heavy (a : ℝ) := endsHeavy a
def three (r : ℝ) := Works r Valid (report r) ∧ ¬ ∃ send : ℝ → Bool, Works r Valid send
def boundedCut (r : ℝ) := 2630476743 < 100000000 * cut r ∧ 100000000 * cut r < 2630476744
def guard (r u a : ℝ) := Valid a ∧ (a ≤ cut r-u ∨ cut r+u ≤ a)
def meter (r : ℝ) (allowed : ℝ → Prop) (eps : ℝ) :=
  ∃ read : ℝ → Answer, ∀ a y, allowed a → |a-y| ≤ eps → Correct r a (read y)
def inventory := slow.length = 120 ∧ fast.length = 244

def CountLaw : Prop :=
inventory

def BracketLaw : Prop :=
allR (fun r => implies (tick r) (boundedCut r))

def PeakLaw : Prop :=
allR (fun r => implies (tick r) (allR (fun a => implies (valid a)
  (both (iffP (lower60 r a) (ltR a (limit r)))
    (both (iffP (tied r a) (eqR a (limit r)))
          (iffP (lower150 r a) (ltR (limit r) a)))))))

def BitLaw : Prop :=
allR (fun r => implies (tick r) (allSend (fun send =>
  iffP (works r send) (allR (fun a => implies (strict r a)
    (iffP (eqB (send a) (send ref)) (ltR a (limit r))))))))

def HeavyLaw : Prop :=
allR (fun r => implies (tick r) (deny (works r heavy)))

def TieLaw : Prop :=
allR (fun r => implies (tick r) (three r))

def GuardLaw : Prop :=
allR (fun r => implies (tick r) (allR (fun u => allR (fun eps =>
  implies (ltR zero u) (implies (leR u one) (implies (leR zero eps)
    (iffP (meter r (guard r u) eps) (ltR eps u))))))))

def NoiseLaw : Prop :=
allR (fun r => implies (tick r) (allR (fun eps => implies (leR zero eps)
  (iffP (meter r (strict r) eps) (eqR eps zero)))))

theorem count_law : CountLaw := by
  unfold CountLaw inventory
  decide +kernel

theorem bracket_law : BracketLaw := by
  intro r h
  exact OtherBit.exact_bracket h.1 h.2

theorem peak_law : PeakLaw := by
  intro r h a v
  exact OtherBit.winner_iff h.1 h.2 v.1 v.2

theorem bit_law : BitLaw := by
  intro r h send
  exact OtherBit.one_bit_iff h.1 h.2 send

theorem heavy_law : HeavyLaw := by
  intro r h
  exact OtherBit.ends_bit_fails h.1 h.2

theorem tie_law : TieLaw := by
  intro r h
  exact OtherBit.three_messages h.1 h.2

theorem side {c a y e u : ℝ} (hp : 0 < u) (room : e < u)
    (gap : a ≤ c-u ∨ c+u ≤ a) (near : |a-y| ≤ e) :
    (y < c → a < c) ∧ (¬ y < c → c < a) := by
  obtain ⟨l,h⟩ := abs_le.mp near
  rcases gap with g|g <;> constructor <;> intro t <;> linarith

def legal (center u a : ℝ) := Valid a ∧ (a ≤ center-u ∨ center+u ≤ a)

open scoped Classical in
def decideSide (center a : ℝ) : Answer :=
  if a < center then .sixty else if a = center then .tie else .oneFifty

/-- Keep the threshold abstract while proving the meter bound. -/
theorem at_center {r center u eps : ℝ} (inside : 26 < center ∧ center < 27)
    (evaluates : ∀ {a}, Valid a → ∀ out, Correct r a out ↔ out = decideSide center a)
    (hp : 0 < u) (hs : u ≤ 1) :
    meter r (legal center u) eps ↔ eps < u := by
  constructor
  · rintro ⟨read,correct⟩
    apply lt_of_not_ge
    intro touch
    have left : legal center u (center - u) :=
      ⟨⟨by linarith,by linarith⟩,Or.inl (le_refl _)⟩
    have right : legal center u (center + u) :=
      ⟨⟨by linarith,by linarith⟩,Or.inr (le_refl _)⟩
    have a := correct _ (center) left (abs_le.mpr ⟨by linarith, by linarith⟩)
    have b := correct _ (center) right (abs_le.mpr ⟨by linarith, by linarith⟩)
    have eq1 := (evaluates left.1 _).mp a
    have eq2 := (evaluates right.1 _).mp b
    have l : center - u < center := by linarith only [hp]
    have g : center < center + u := by linarith only [hp]
    rw [decideSide, ite_eq_left l] at eq1
    rw [decideSide, ite_eq_right (not_lt_of_ge g.le), ite_eq_right g.ne'] at eq2
    exact Answer.noConfusion (eq1.symm.trans eq2)
  · intro room
    classical
    refine ⟨fun y => if y < center then .sixty else .oneFifty, ?_⟩
    rintro a y ⟨v,side⟩ near
    have reply := EndShare.side hp room side near
    apply (evaluates v _).mpr
    change (if y < center then Answer.sixty else .oneFifty) = decideSide center a
    unfold decideSide
    split
    · next hlt => exact (ite_eq_left (reply.1 hlt)).symm
    · next hge =>
      have g := reply.2 hge
      rw [ite_eq_right (not_lt_of_ge g.le), ite_eq_right g.ne']

theorem guard_law : GuardLaw := by
  intro r h u eps hp hs _
  exact at_center (r:=r) (center:=cut r) (u:=u) (eps:=eps) (OtherBit.interior h.1 h.2)
    (fun va out => OtherBit.correct_iff h.1 h.2 va out) hp hs

theorem noise_law : NoiseLaw := by
  intro r h eps he
  change 0 ≤ eps at he
  constructor
  · rintro ⟨read,ok⟩
    change eps = 0
    by_contra diff
    let u := min eps 1
    have pos : 0 < u := lt_min (lt_of_le_of_ne he (Ne.symm diff)) (by norm_num)
    have use : meter r (guard r u) eps := by
      refine ⟨read,?_⟩
      rintro a y ⟨v,side⟩ near
      apply ok a y ⟨v,?_⟩ near
      rcases side with t|t <;> linarith
    exact (not_lt_of_ge (min_le_left eps 1))
      ((guard_law r h u eps pos (min_le_right eps 1) he).mp use)
  · intro z
    change eps = 0 at z
    subst eps
    refine ⟨OtherBit.report r, ?_⟩
    intro a y s near
    have eq : a = y := sub_eq_zero.mp (abs_nonpos_iff.mp near)
    subst y
    exact (OtherBit.correct_iff h.1 h.2 s.1 _).mpr rfl

end EndShare
