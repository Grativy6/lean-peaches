import Twins
namespace Swings
open OneMore.Swap

-- i and j are zero-based reply indices. The affected stops are i+1 and j+1.
def apart (i j : Nat) := i+1<j ∨ j+1<i
def edit (f : Feed) (i j : Nat) := swap (swap f i) j
def pulse (u v : Feed) (i : Nat) :=
  u i=v i ∧ u (i+2)=v (i+2) ∧ u (i+1)+v (i+1)=u i+u (i+2)
def outcome (u v : Feed) (i j : Nat) := v (j+1)-u (i+1)
def dropAt (u v : Feed) (i : Nat) := u (i+1)-v (i+1)
def within (d h w : Int) := -(d/2)<w ∧ w<h/2
def log (u v : Feed) (i j : Nat) (d h : Int) :=
  ∀ t,v t-u t=if t=i+1 then -d else if t=j+1 then h else 0

variable {c i j : Nat} {f u v : Feed} {d h w : Int}

theorem reflect (c : Nat) (f : Feed) (i : Nat) :
    net c f (i+1)+net c (swap f i) (i+1)=net c f i+net c f (i+2) := by
  rw [adjustment]
  change net c f (i+1)+(net c f (i+1)-(gain f i-gain f (i+1)))=net c f i+net c f (i+1+1)
  simp only [net,gain,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
  omega

theorem pulses (c : Nat) (f : Feed) (sep : apart i j) :
    pulse (net c f) (net c (edit f i j)) i ∧ pulse (net c (edit f i j)) (net c f) j := by
  unfold apart at sep
  let a := net c f
  let b := net c (edit f i j)
  have same (t : Nat) (x : t≠i+1) (y : t≠j+1) : b t=a t := by
    exact (unchanged_net y).trans (unchanged_net x)
  have pi := same i (by omega) (by omega)
  have qi := same (i+2) (by omega) (by omega)
  have pj := same j (by omega) (by omega)
  have qj := same (j+2) (by omega) (by omega)
  refine ⟨⟨pi.symm,qi.symm,?_⟩,pj,qj,?_⟩
  · unfold edit
    rw [unchanged_net (by omega : i+1≠j+1)]
    exact reflect _ _ _
  · change b (j+1)+a (j+1)=b j+b (j+2)
    have p := reflect c (swap f i) j
    rw [unchanged_net (by omega : j+1≠i+1),unchanged_net (by omega : j≠i+1),
        unchanged_net (by omega : j+2≠i+1)] at p
    rw [pj,qj,Int.add_comm];exact p

theorem completeLog (c : Nat) (f : Feed) (_sep : apart i j) :
    let u := net c f
    let v := net c (edit f i j)
    log u v i j (dropAt u v i) (dropAt v u j) := by
  intro u v t
  split
  · subst t;unfold dropAt;omega
  split
  · subst t;rfl
  rename_i x y
  have same : v t=u t := (unchanged_net y).trans (unchanged_net x)
  omega

theorem localPrice (sep : apart i j) (peak : pulse u v i)
    (old : Best u (i+1)) (new : Best v (j+1)) :
    2≤dropAt u v i ∧ -(dropAt u v i/2)<outcome u v i j := by
  unfold apart at sep
  obtain ⟨a,b,mid⟩ := peak
  have := old i (by omega)
  have := old (i+2) (by omega)
  have := new i (by omega)
  have := new (i+2) (by omega)
  unfold dropAt outcome;omega

theorem limit (sep : apart i j) (old : Best (net c f) (i+1))
    (new : Best (net c (edit f i j)) (j+1)) :
    let u := net c f
    let v := net c (edit f i j)
    2≤dropAt u v i ∧ 2≤dropAt v u j ∧
      within (dropAt u v i) (dropAt v u j) (outcome u v i j) := by
  obtain ⟨l,r⟩ := pulses c f sep
  obtain ⟨a,b⟩ := localPrice sep l old new
  obtain ⟨e,g⟩ := localPrice (show apart j i from Or.symm sep) r new old
  exact ⟨a,e,b,by unfold outcome at *;omega⟩

theorem fromLog (sep : apart i j) (old : Best (net c f) (i+1))
    (new : Best (net c (edit f i j)) (j+1))
    (seen : log (net c f) (net c (edit f i j)) i j d h) :
    within d h (outcome (net c f) (net c (edit f i j)) i j) := by
  have l := seen (i+1);have r := seen (j+1)
  have rule := (limit sep old new).2.2
  unfold apart at sep
  simp only [show j+1≠i+1 by omega,↓reduceIte] at l r
  unfold within dropAt at rule
  unfold within;omega
end Swings
