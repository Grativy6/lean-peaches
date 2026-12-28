import FourSigns
import ImageForm
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
import ThreeKnots
import FourY
import ThreeX
import Secants
import Parabola
import FewValues
import PickEvents
import BowForm
noncomputable section
namespace Cap
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192


def guide (w : K) :=
  bow 36363880 2047489 98 w

def height (q d : Q) (t : K) :=
  100000000*ratio q d t

def Close (w z : K) := guide w-190<z ∧ z<guide w+190
def Mark (p q d : Q) (w : K) := ∃ t : K, 0≤t ∧ t≤1 ∧ wave 10 p d t=w ∧ Close w (height q d t)

theorem bend_law (a b c r s t : K) (u : a+2≤b) (v : b+2≤c)
    (x : Close a r) (y : Close b s) (z : Close c t) : signed a b c r s t < 0 := by
  have p := mul_lt_mul_of_pos_left z.2 (show 0<b-a by linarith)
  have q := mul_lt_mul_of_pos_left x.2 (show 0<c-b by linarith)
  have h := mul_lt_mul_of_pos_left y.1 (show 0<c-a by linarith)
  have f : 4≤(b-a)*(c-b) := by nlinarith
  have e := mul_le_mul_of_nonneg_right f (show 0≤c-a by linarith)
  have w : signed a b c (guide a+190) (guide b-190) (guide c+190)<0 := by
    rw [margin_law]
    unfold guide
    rw [bow_law]
    unfold BowForm.dist
    linarith
  unfold signed at *
  linarith

theorem project_law (p q d : Q) (t : K) (h : 0<val d t) :
    row3 p q d t = mkQ (ratio p d t*val d t) (ratio q d t*val d t) (val d t) := by
  unfold ratio row3
  rw [div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne']

theorem shape_law (p q d : Q) (ok : Allowed p q d) (a b c : K)
    (u : a+2≤b) (v : b+2≤c) (x : Mark p q d a) (y : Mark p q d b) (z : Mark p q d c) :
    volume p q d ≠ 0 := by
  obtain ⟨i,lo,hi,p1,m1⟩ := x
  obtain ⟨j,lo',hi',p2,m2⟩ := y
  obtain ⟨k,lo'',hi'',p3,m3⟩ := z
  have h := bend_law _ _ _ _ _ _ u v m1 m2 m3
  intro zero
  have l := ok.1 i lo hi
  have r := ok.1 j lo' hi'
  have s := ok.1 k lo'' hi''
  have w := van_law p q d i j k
  rw [Cap.project_law p q d i l,Cap.project_law p q d j r,Cap.project_law p q d k s,
    BowForm.project_law,zero,mul_zero] at w
  have g := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp w).resolve_right s.ne')).resolve_right r.ne')).resolve_right l.ne'
  rw [←p1,←p2,←p3] at h
  unfold wave height at h
  rw [rescale_law,g] at h
  linarith

theorem move_law (q d : Q) (leg : Legal d) (rise : Rising q d) (s t : K)
    (lo : 0≤s) (g : s≤t) (hi : t≤1) : height q d s≤height q d t := by
  rcases g.eq_or_lt with e|e
  · rw [e]
  have a : ratio q d s < ratio q d t := by
    unfold ratio
    rw [div_lt_div_iff₀ (leg _ lo (g.trans hi)) (leg _ (lo.trans g) hi)]
    exact sub_pos.mp (rise s t lo e hi)
  unfold height;linarith

def Band (q d : Q) (w l u : K) :=
  (guide w-190)*val d (l/2000000000)<100000000*val q (l/2000000000) ∧
  100000000*val q (u/2000000000)<(guide w+190)*val d (u/2000000000)

theorem transfer_law (n : Nat) (g : 8≤n) (p q d : Q) (ok : Allowed p q d)
    (w l u f : K) (j : Int) (info : Guide originX w l u f j)
    (band : Band q d w l u) (read : Agrees n originX p d w) : Mark p q d w := by
  obtain ⟨A,B,C,D,E,F,G,H,I,J⟩ := info
  obtain ⟨a,b,ha,⟨r,s,y⟩,h⟩ := read
  obtain ⟨r1,r2⟩ := bound_law originX base base_law parent_law.2.1 w (f/2000000000)
    ((f+1)/2000000000) a ha (by linarith) (by linarith) I (by linarith) J
  obtain ⟨lo,hi⟩ := clock_law n g a b f l u j C D E F G H (by linarith) (by linarith) h
  refine ⟨b,r,s,(sign_law 10 p d _ _ ok.1 r s).2.2.mp y,?_,?_⟩
  · apply lt_of_lt_of_le _ (move_law q d ok.1 ok.2.2 (l/2000000000) b (by linarith) (by linarith) s)
    unfold height ratio
    rw [←mul_div_assoc,lt_div_iff₀ (ok.1 _ (by linarith) (by linarith))]
    exact band.1
  · apply lt_of_le_of_lt (move_law q d ok.1 ok.2.2 b (u/2000000000) r (by linarith) (by linarith))
    unfold height ratio
    rw [←mul_div_assoc,div_lt_iff₀ (ok.1 _ (by linarith) (by linarith))]
    exact band.2
end Cap
