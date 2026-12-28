import FourSigns
import ImageForm
import ConicClock
noncomputable section
namespace WallTimes
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192


def originX : Q :=
  mkQ 50815377200 1461588522072 1053987403

def originY : Q :=
  mkQ 502437894672 598250497992 (-205264479)

def rivalX : Q :=
  mkQ 3836648 110346489 (-89375)

def rivalY : Q :=
  mkQ 37934910 45110760 (-84490)

def rivalD : Q :=
  mkQ 100000000 (-200000) 150

def Hit (p d : Q) (w t : K) := 0≤t ∧ t≤1 ∧ swing 10 p d w t=0
def CoPrint (n : Nat) (a b : K) :=
  ∃ i : Int, Seen i (2*10^n*a) ∧ Seen i (2*10^n*b)
def Agrees (n : Nat) (x p d : Q) (w : K) :=
  ∃ a b : K, Hit x base w a ∧ Hit p d w b ∧ CoPrint n a b

theorem pivot_law (t : K) :
    val originX t=val numX t-844*val base t ∧ val originY t=val numY t+87*val base t := by
  simp only [val,originX,originY,numX,numY,base,qa,qb,qc,mkQ]
  constructor <;> ring

theorem rise_law (p d : Q)
    (slope : ∀ s t : K, 0≤s → s<t → t≤1 → 0<slopeGap p d s t) :
    Rising p d := by
  intro s t l g r
  unfold stride
  rw [ImageForm.motion_law]
  exact mul_pos (by linarith) (slope s t l g r)

theorem parent_law : Allowed originX originY base := by
  refine ⟨base_law, rise_law _ _ ?_,rise_law _ _ ?_⟩
  all_goals
    intro s t a b c
    have pos : 0≤s*t := mul_nonneg a (by linarith)
    norm_num [slopeGap,originX,originY,base,mkQ,qa,qb,qc]
    linarith

theorem rival_law : Allowed rivalX rivalY rivalD := by
  refine ⟨?_,rise_law _ _ ?_,rise_law _ _ ?_⟩
  · intro t l r
    simp only [val,rivalD,mkQ,qa,qb,qc]
    nlinarith [sq_nonneg t]
  all_goals
    intro s t a b c
    have pos : s*t≤1 := by nlinarith
    have pos' : 0≤s*t := mul_nonneg a (by linarith)
    norm_num [slopeGap,rivalX,rivalY,rivalD,mkQ,qa,qb,qc]
    linarith

theorem ellipse_law : Oval rivalX rivalY rivalD := by
  constructor
  · exact drawing_law _ _ _ rival_law.1 (by norm_num [volume,inner3,perp,rivalX,rivalY,rivalD,qa,qb,qc,mkQ])
  rw [outline_law]
  norm_num [volume,inner3,perp,area,rivalX,rivalY,rivalD,qa,qb,qc,mkQ]

theorem travel_law (p d : Q) (leg : Legal d) (rise : Rising p d) (w a b : K)
    (lo : 0≤a) (lt : a<b) (hi : b≤1) :
    (swing 10 p d w a = 0 → 0 < swing 10 p d w b) ∧
    (swing 10 p d w b = 0 → swing 10 p d w a < 0) := by
  have x := leg a lo (by linarith)
  have y := leg b (by linarith) hi
  have e : swing 10 p d w b*val d a - swing 10 p d w a*val d b = 20*stride p d a b := by
    unfold swing stride;ring
  have z := rise a b lo lt hi
  constructor
  · intro k;rw [k] at e;exact pos_of_mul_pos_left (by linarith) x.le
  · intro k;rw [k] at e;exact neg_of_mul_neg_left (by linarith) y.le

theorem bound_law (p d : Q) (leg : Legal d) (rise : Rising p d) (w a b t : K) (hit : Hit p d w t)
    (lo : 0≤a) (ab : a<b) (l : swing 10 p d w a<0) (hi : b≤1) (r : 0<swing 10 p d w b) :
    a<t ∧ t<b := by
  obtain ⟨x,y,z⟩ := hit
  constructor
  · rcases lt_trichotomy a t with h|h|h
    · exact h
    · subst a;linarith
    have g := (travel_law _ _ leg rise w t a x h (by linarith)).1 z
    linarith
  · rcases lt_trichotomy t b with h|h|h
    · exact h
    · subst b;linarith
    have g := (travel_law _ _ leg rise w b t (by linarith) h y).2 z
    linarith

theorem close_law (n : Nat) (g : 9≤n) (a b : K) (h : CoPrint n a b) :
    2000000000*a-2≤2000000000*b ∧ 2000000000*b≤2000000000*a+2 := by
  obtain ⟨j,⟨l,r⟩,⟨u,v⟩⟩ := h
  have k : (1000000000:K) ≤ 10^n := by
    have e := pow_le_pow_right₀ (show (1:K) ≤ 10 by norm_num) g
    norm_num at e; exact e
  constructor
  · by_contra! bad
    have q := mul_nonneg (show (0:K)≤10^n-1000000000 by linarith) (show 0≤a-b by linarith)
    linarith
  · by_contra! bad
    have q := mul_nonneg (show (0:K)≤10^n-1000000000 by linarith) (show 0≤b-a by linarith)
    linarith
end WallTimes
