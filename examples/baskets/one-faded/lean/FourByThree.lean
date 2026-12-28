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
import FourKnots
import Survival
noncomputable section
namespace FourByThree
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway Bump FineRates NewClock FourKnots Survival
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




theorem stamp_law (n : Nat) (p d u : Q) (w t : K) (leg : Legal d) (x : 0≤t) (y : t≤1)
    (read : wave 10 u base t=w) (matchAt : val p t=val d t*ratio u base t) :
    Agrees n u p d w := by
  have nt := (leg t x y).ne'
  have eq : ratio p d t=ratio u base t := by
    rw [ratio,matchAt,mul_comm, mul_div_cancel_right₀ _ nt]
  have step : Times 1 (fun _ => t) := ⟨fun _ _ => ⟨x,y⟩,fun i j s g => by omega⟩
  rw [←read]
  exact PickEvents.exact_law n 1 _ _ _ _ leg step (fun _ _ => eq) 0 (by decide)

theorem scene_law (n : Nat) (a b c e r s t : K)
    (w : 0≤a) (x : a<b) (y : b<c) (z : c<e) (v : e≤1)
    (u : 0≤r) (j : r<s) (k : s<t) (g : t≤1) :
    ∃ p q d : Q, Allowed p q d ∧ ¬Hyper p q d ∧
    (∀ i, i=a ∨ i=b ∨ i=c ∨ i=e → Agrees n originX p d (wave 10 originX base i)) ∧
    (∀ i, i=r ∨ i=s ∨ i=t → Agrees n originY q d (wave 10 originY base i)) := by
  let d := newD a b c e
  obtain ⟨lit,disc⟩ := NewClock.shape_law a b c e w x y z v
  let p := follow originX d a b c
  let q := follow originY d r s t
  have h := legal_law d lit
  have inc := follow_law originX d lit a b c w x y (by linarith) (Or.inl rfl)
  have incy := follow_law originY d lit r s t u j k g (Or.inr rfl)
  refine ⟨p,q,d,⟨h,inc,incy⟩,?_,?_,?_⟩
  · intro ok
    have bad := ok.2
    rw [outline_law] at bad
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) disc.le)) bad
  · obtain ⟨h1,h2,h3⟩ := matches_law originX d a b c w x y (by linarith)
    have h4 := through_law _ _ _ _ w x y z v
    intro i guard
    rcases guard with rfl|rfl|rfl|rfl <;>
      apply stamp_law n _ _ _ _ _ h (by linarith) (by linarith) rfl <;> assumption
  · obtain ⟨h1,h2,h3⟩ := matches_law originY d r s t u j k g
    intro i guard
    rcases guard with rfl|rfl|rfl <;>
      apply stamp_law n _ _ _ _ _ h (by linarith) (by linarith) rfl <;> assumption

def NeedFive (X : K → Prop) :=
  ∀ a b c e : K, XWall a → XWall b → XWall c → XWall e → a<b → b<c → c<e →
    ¬(∀ w, Use X w → w=a ∨ w=b ∨ w=c ∨ w=e)

theorem horizontal_law (n : Nat) (X Y : K → Prop) (ok : Safe n X Y) : NeedFive X := by
  intro A B C E aw bw cw ew ab bc ce cover
  obtain ⟨xs,ys⟩ := AllFour.all_law n (fun _ => True) (fun _ => True) _ _ _ (complete_law n)
  obtain ⟨a,al,ah,av⟩ := instant_law _ _ _ _ _ (xs A ⟨aw,trivial⟩)
  obtain ⟨b,bl,bh,bv⟩ := instant_law _ _ _ _ _ (xs B ⟨bw,trivial⟩)
  obtain ⟨c,cl,ch,cv⟩ := instant_law _ _ _ _ _ (xs C ⟨cw,trivial⟩)
  obtain ⟨e,el,eh,ev⟩ := instant_law _ _ _ _ _ (xs E ⟨ew,trivial⟩)
  obtain ⟨r,rl,rh,rv⟩ := instant_law _ _ _ _ _ (ys.1 trivial)
  obtain ⟨s,sl,sh,sv⟩ := instant_law _ _ _ _ _ (ys.2.1 trivial)
  obtain ⟨t,tl,th,tv⟩ := instant_law _ _ _ _ _ (ys.2.2.1 trivial)
  have f := order_law _ parent_law.2.1 _ _ bl ah (by linarith)
  have f1 := order_law _ parent_law.2.1 _ _ cl bh (by linarith)
  have f2 := order_law _ parent_law.2.1 _ _ el ch (by linarith)
  have f3 := order_law _ parent_law.2.2 _ _ sl rh (by linarith)
  have f4 := order_law _ parent_law.2.2 _ _ tl sh (by linarith)
  obtain ⟨p,q,d,w,bad,i,j⟩ := scene_law n _ _ _ _ _ _ _ al f f1 f2 eh rl f3 f4 th
  apply bad
  apply ok.2 15 p q d w
  · intro z m
    rcases cover _ m with k|k|k|k
    · rw [k,←av];exact i _ (Or.inl rfl)
    · rw [k,←bv];exact i _ (Or.inr (Or.inl rfl))
    · rw [k,←cv];exact i _ (Or.inr (Or.inr (Or.inl rfl)))
    · rw [k,←ev];exact i _ (Or.inr (Or.inr (Or.inr rfl)))
  · refine ⟨fun _ => ?_,fun _ => ?_,fun _ => ?_,fun h => (h.2 rfl).elim⟩
    · rw [←rv];exact j _ (Or.inl rfl)
    · rw [←sv];exact j _ (Or.inr (Or.inl rfl))
    · rw [←tv];exact j _ (Or.inr (Or.inr rfl))
end FourByThree
