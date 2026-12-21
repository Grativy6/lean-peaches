import Voices
import PairCases

/- Mask bits refer only to vetoed releases. A pulse still arrives,
   its previous fractional contents still leak and its supply remains.
   No compensating release or second actuation is made. -/
noncomputable section
namespace Skip
open Travel Leaky Drain Bucket Tubes

structure Mask where
  no15 : Bool
  no16 : Bool

def normal : Mask := ⟨false,false⟩
def only15 : Mask := ⟨true,false⟩
def only16 : Mask := ⟨false,true⟩
def both : Mask := ⟨true,true⟩

def off (m : Mask) (i : ℕ) :=
  (decide (i=14) && m.no15) || (decide (i=15) && m.no16)

/-- One possible actuation on a pulse. This definition keeps the entire
    balance in storage on a skipped pulse, even above one unit. -/
def after (m : Mask) (i : ℕ) (t z u : ℝ) :=
  if off m i then u else keep 25 t u + Wake.kick t u z

def level (m : Mask) (f : ℝ) (t z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => after m i (t i) (z i) (speed*level m f t z i+f)

def rawLevel (m : Mask) (f : ℝ) (t z : ℕ → ℝ) (i : ℕ) :=
  speed*level m f t z i+f

def drain (m : Mask) (i : ℕ) (t z u : ℝ) :=
  if off m i then 0 else release 25 t u - Wake.kick t u z

theorem conserved (m : Mask) (i : ℕ) (t z u : ℝ) :
    after m i t z u + drain m i t z u = u := by
  unfold after drain
  split
  · simp
  unfold keep
  ring

theorem stays {m : Mask} {i : ℕ} (no : off m i = true) (t z u : ℝ) :
    after m i t z u = u ∧ drain m i t z u = 0 := by simp [after,drain,no]

theorem control (f : ℝ) (t z : ℕ → ℝ) (i : ℕ) :
    level normal f t z i = Wake.level f t z i := by
  induction i with
  | zero => simp [level,Wake.level]
  | succ i ih =>
    rw [level,ih,Wake.step]
    simp [after,Wake.incoming,off,normal]

/-- A prediction for enabled pulses. The certificate below checks it
    from the new incoming levels in all four plans. -/
def mode (m : Mask) (i : ℕ) :=
  if decide (i=16) && m.no16 then Mode.full else plan i

def moves (m : Mask) (i : ℕ) := !off m i && decide (mode m i ≠ .dry)
def released (m : Mask) (i : ℕ) (t u : ℝ) : Prop :=
  off m i = false ∧ 0 < release 25 t u

def safeBox (m : Mask) (i : ℕ) (x : Box) : Bool :=
  if off m i then true else
  safe (mode m i) x && (decide (mode m i = .dry) || decide (1000001000000 ≤ x.l))

def regionOK (m : Mask) (i : ℕ) (t z u : ℝ) :=
  (off m i = false → region (mode m i) t u) ∧
  (released m i t u ↔ moves m i = true) ∧
  0 ≤ drain m i t z u

theorem active {m : Mask} {i : ℕ} {x : Box} {t z u : ℝ}
    (ok : safeBox m i x = true) (p : holds x u)
    (ht : |t-1| ≤ rate 1000) (hz : |z| ≤ rate 500) :
    regionOK m i t z u := by
  by_cases h : off m i = true
  · simp [regionOK,released,drain,moves,h]
  have e : off m i = false := Bool.eq_false_iff.mpr h
  rw [safeBox,ite_eq_right h,Bool.and_eq_true_iff] at ok
  have r := safe_region ok.1 p ht
  have b := (behavior r).1
  refine ⟨fun _ => r, by simp [released,moves,e,b],?_⟩
  rw [drain,ite_eq_right h,Wake.kick]
  split
  · rename_i move
    have l : 1000001000000 ≤ x.l := by simpa [b.mp move] using ok.2
    have q := (show (1000001000000:ℝ) ≤ x.l by exact_mod_cast l).trans p.1
    norm_num [rate,S,abs_le] at q ht hz
    rw [sub_nonneg,release,le_min_iff]
    constructor <;> linarith [ht.2,hz.2,le_max_right (0:ℝ) (u-t)]
  · rw [sub_zero,release]
    exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_max_left _ _))

theorem end_modes (m : Mask) :
    mode m 14 = .slope ∧ mode m 15 = .full ∧
    mode m 16 = (if m.no16 then .full else .slope) ∧ off m 16 = false := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> decide

end Skip
