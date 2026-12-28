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
import Cap
import BandTable
import TileChoice
import SwapY
import FourRivals
import AllFour
import FineWindows
import OneAway
import Bump
import FineRates
import NewClock
noncomputable section
namespace FourKnots
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway Bump FineRates NewClock
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192


def extra (a b c e : K) :=
  shift originX a b (-2500000000*ratio originX base b) (tilt b c e * ratio originX base c - 2500000000 * sec originX b c)

theorem unique_law (p q : Q) (a b c : K) (x : a<b) (y : b<c)
    (m : val p a=val q a) (n : val p b=val q b) (k : val p c=val q c) :
    ∀ t, val p t=val q t := by
  have red (s : K) (h : val p s=val q s) :
      p2 (qa p-qa q) (qb p-qb q) (qc p-qc q) s=0 := by
    unfold val at h;unfold p2 p1;linarith
  obtain ⟨g,h,i⟩ := quadratic_law _ _ _ _ _ _ x y (red _ m) (red _ n) (red _ k)
  intro t
  unfold val
  rw [sub_eq_zero.mp g,sub_eq_zero.mp h,sub_eq_zero.mp i]

theorem extra_law (a b c e t : K) (l : 0≤t) (r : t≤1) :
    val (extra a b c e) t - val (newD a b c e) t*ratio originX base t =
      (t-a)*(-2500000000*(ratio originX base b+(t-b)*sec originX b c-ratio originX base t)+
        tilt b c e*(t-b)*(ratio originX base c-ratio originX base t)) := by
  have s : val base t*ratio originX base t=val originX t := by
    unfold ratio;rw [mul_div_cancel₀ _ (base_law t l r).ne']
  unfold extra newD
  rw [shift_law,shift_law]
  unfold swingTerm
  linarith only [s]

theorem through_law (a b c e : K) (l : 0≤a) (x : a<b) (y : b<c) (z : c<e) (r : e≤1) :
    val (follow originX (newD a b c e) a b c) e =
      val (newD a b c e) e*ratio originX base e := by
  let p := extra a b c e
  let d := newD a b c e
  have f := Secants.first_law originX b c (by linarith) y (by linarith)
  have g := Secants.first_law originX c e (by linarith) z r
  have q : ratio originX base c = ratio originX base b+(c-b)*sec originX b c := by linarith
  have t : ratio originX base e = ratio originX base c+(e-c)*sec originX c e := by linarith
  have i : val p a=val d a*ratio originX base a := by
    apply sub_eq_zero.mp;unfold p d;rw [extra_law a b c e a l (by linarith)];ring
  have j : val p b=val d b*ratio originX base b := by
    apply sub_eq_zero.mp;unfold p d;rw [extra_law a b c e _ (by linarith) (by linarith)];ring
  have k : val p c=val d c*ratio originX base c := by
    apply sub_eq_zero.mp;unfold p d;rw [extra_law a b c e _ (by linarith) (by linarith),q];ring
  obtain ⟨a1,b1,c1⟩ := matches_law originX d a b c l x y (by linarith)
  have same := unique_law _ p _ _ _ x y (a1.trans i.symm) (b1.trans j.symm) (c1.trans k.symm)
  change val (follow originX d a b c) e = val d e*ratio originX base e
  rw [same e]
  apply sub_eq_zero.mp
  unfold p d;rw [extra_law a b c e _ (by linarith) r,t,q]
  have h := Secants.second_law originX b c e (by linarith) y z r
  have m := (tune_law b c e (by linarith) y z r).2.2
  have aff := Bump.fourth_law b c e (-2500000000) (tilt b c e) (ratio originX base b)
    (sec originX b c) (sec originX c e) (turnRate originX b c e)
  rw [aff,m,h]
  ring
end FourKnots
