import Solids
import SixOrders

noncomputable section
open Real PrimeRibbon PrimeRibbon.Route

namespace GoldenTurns

def eqN (a b : Nat) := a = b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
abbrev Scalar := ℝ
def allR (p : Scalar → Prop) := ∀ t, p t
def eqR (a b : Scalar) := a = b
def ltR (a b : Scalar) := a < b
def addR (a b : Scalar) := a + b
def subR (a b : Scalar) := a - b
def mulR (a b : Scalar) := a * b
def sqR (a : Scalar) := a ^ 2
def ratioG := Real.goldenRatio
def r0 : Scalar := 0
def r1 : Scalar := 1
def r2 : Scalar := 2
def r4 : Scalar := 4
def circle := Real.pi
def sine := Real.sin
def inWindow := PrimeRibbon.Window
def each (p : Route → Prop) := ∀ r, p r
def same (r s : Route) := r = s
def measure (t : Scalar) (r : Route) := discrepancy (PrimeRibbon.unit t) r
def classOf := bucket
def bit := before23
def leftTie := r253
def rightTie := r325

def MatchEdge : Scalar → Prop :=
fun x => eqR (addR (addR r1 (sqR (subR r1 x))) (sqR x)) r4

def Angle : Scalar → Scalar :=
fun x => mulR circle (subR r4 (mulR r2 x))

def Readable : Scalar → Prop :=
fun t => each (fun r => each (fun s => implies (eqR (measure t r) (measure t s))
  (implies (eqB (bit r) (bit s)) (same r s))))

def EdgeLaw : Prop :=
allR (fun x => implies (ltR r0 x) (iffP (MatchEdge x) (eqR x ratioG)))

def WindowLaw : Prop :=
inWindow (Angle ratioG)

def TieLaw : Prop :=
allR (fun t => both (eqR (measure t leftTie) (measure t rightTie))
  (negP (eqB (bit leftTie) (bit rightTie))))

def ClassesLaw : Prop :=
allR (fun t => implies (inWindow t) (each (fun r => each (fun s =>
  iffP (eqR (measure t r) (measure t s)) (eqN (classOf r) (classOf s))))))

def BitLaw : Prop :=
allR (fun t => implies (inWindow t) (Readable t))

def CarryLaw : Prop :=
allR (fun x => implies (ltR r0 x) (implies (MatchEdge x) (Readable (Angle x))))

def ExactLaw : Prop :=
allR (fun t => iffP (Readable t)
  (both (negP (eqR (sine t) r0))
    (both (negP (eqR (sine (mulR r2 t)) r0))
          (negP (eqR (addR (sine t) (sine (mulR r2 t))) r0)))))

theorem edge_law : EdgeLaw := by
  intro x h
  exact OrchardSolids.forced h

theorem window_law : WindowLaw := by
  have h : Angle ratioG = PrimeRibbon.golden := by
    unfold Angle ratioG Real.goldenRatio circle r4 r2 subR mulR PrimeRibbon.golden
    ring
  unfold WindowLaw
  rw [h]
  exact PrimeRibbon.inside

theorem tie_law : TieLaw := by
  exact PrimeRibbon.collision

theorem classes_law : ClassesLaw := by
  intro t ok
  exact PrimeRibbon.unit_classes ok

theorem bit_law : BitLaw := by
  intro t ok r s area bitEq
  exact PrimeRibbon.one_bit ok (a₁ := r) (a₂ := s) (Prod.ext area bitEq)

theorem carry_law : CarryLaw := by
  intro x pos h
  have e : x = ratioG := (edge_law x pos).mp h
  rw [e]
  exact bit_law _ window_law

set_option maxHeartbeats 1200000 in
theorem exact_law : ExactLaw := by
  intro t
  unfold iffP Readable each implies eqR measure bit eqB same both negP sine addR mulR r0 r2
  simp only [PrimeRibbon.unit_area]
  constructor
  · intro h
    refine ⟨fun ha => ?_,fun hc => ?_,fun hac => ?_⟩
    · have e := h r235 r253 (by simp [score,ha]) rfl
      cases e
    · have e := h r253 r523 (by simp [score,hc]) rfl
      cases e
    · have e := h r235 r523 (by simp only [score]; linarith) rfl
      cases e
  · rintro ⟨ha,hc,hac⟩ r s eq be
    cases r <;> cases s <;> first | rfl | contradiction | (simp only [score] at eq; first | exact (ha (by linarith)).elim | exact (hc (by linarith)).elim | exact (hac (by linarith)).elim)

end GoldenTurns
