import EveryChange

namespace Swings
open OneMore.Swap
def touch (i j : Nat) := i+1=j ∨ j+1=i
def wide (d h w : Int) := -d<2*w ∧ 2*w<h
def touching (d h w : Int) : Prop :=
  ∃ (c i j : Nat) (f : Feed), touch i j ∧ Valid f ∧
    Best (net c f) (i+1) ∧ Best (net c (edit f j i)) (j+1) ∧
    log (net c f) (net c (edit f j i)) i j d h ∧
    outcome (net c f) (net c (edit f j i)) i j=w
variable {d h w : Int} {c i j : Nat} {f : Feed}

theorem firstGone (pair : touch i j) (old : Best (net c f) (i+1)) :
    ¬Best (net c (edit f i j)) (j+1) := by
  intro new
  let u := net c f
  let mid := net c (swap f i)
  let v := net c (edit f i j)
  have head : u (i+1)+mid (i+1)=u i+u (i+2) := reflect c f i
  have tail : mid (j+1)+v (j+1)=mid j+mid (j+2) := reflect c _ j
  have lo : u i<u (i+1) := old i (by omega)
  have hi : u (i+2)<u (i+1) := old _ (by omega)
  have front : v j<v (j+1) := new _ (by omega)
  have endAt : v (j+2)<v (j+1) := new _ (by omega)
  have left : v j=mid j := unchanged_net (by omega)
  have right : v (j+2)=mid (j+2) := unchanged_net (by omega)
  have kept : mid (j+1)=u (j+1) := unchanged_net (by unfold touch at pair;omega)
  rcases pair with eq|eq
  · subst j
    rw [show i+1+1=i+2 by omega] at tail kept endAt
    omega
  · rw [eq] at tail kept front
    rw [show j+2=i+1 by omega] at tail
    omega

theorem underPeak {u : Feed} {a : Nat} (h : Best u a) (k : Nat) :
    u k+u (k+2)<2*u a := by
  by_cases e : k=a
  · rw [e];have := h (a+2) (by omega);omega
  have := h k e
  by_cases r : k+2=a
  · rw [r];omega
  have := h (k+2) r;omega

theorem touchBound (pair : touch i j) (old : Best (net c f) (i+1))
    (new : Best (net c (edit f j i)) (j+1))
    (seen : log (net c f) (net c (edit f j i)) i j d h) :
    wide d h (outcome (net c f) (net c (edit f j i)) i j) := by
  unfold touch at pair
  have first := reflect c f j
  have last := reflect c (swap f j) i
  have top := underPeak old j
  have bot := underPeak new i
  have a := seen (i+1);have b := seen (j+1)
  simp only [show j+1≠i+1 by omega,↓reduceIte] at a b
  unfold wide outcome edit at *
  rw [unchanged_net (show i+1≠j+1 by omega)] at last
  rw [unchanged_net (show i≠i+1 by omega),unchanged_net (show i+2≠i+1 by omega)] at bot
  have keep : net c (swap (swap f j) i) (j+1)=net c (swap f j) (j+1) :=
    unchanged_net (by omega)
  omega
end Swings
