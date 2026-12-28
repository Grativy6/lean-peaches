import EveryChange
import TheLastMeter

namespace Swings
open OneMore.Swap

-- A row lists net increments. Adding the known cost gives the gross inventory.
def Scene (d h : Int) (c i j : Nat) (r : Row) (w : Int) :=
  let f := book c r
  apart i j ∧ Valid f ∧ Best (net c f) (i+1) ∧ Best (net c (edit f i j)) (j+1) ∧
    log (net c f) (net c (edit f i j)) i j d h ∧
    outcome (net c f) (net c (edit f i j)) i j=w

abbrev Encoder := Nat → Nat → Nat → Row → Nat
def usable (d h : Int) (m : Nat) (tag : Encoder) :=
  (∀ c i j r w, Scene d h c i j r w → tag c i j r<m) ∧
  ∀ c i j r s w z, Scene d h c i j r w → Scene d h c i j s z →
    (gross c r).Perm (gross c s) → value c r (i+1)=value c s (i+1) →
    tag c i j r=tag c i j s → w=z
def priced (d h : Int) (m : Nat) := ∃ tag, usable d h m tag
def count (d h : Int) := (d/2+h/2-1).toNat
def rank (d w : Int) := (w+d/2-1).toNat
def changeAt (h : Int) (c i j : Nat) (r : Row) := value c r (j+1)+h-value c r (i+1)
def send (d h : Int) : Encoder := fun c i j r => rank d (changeAt h c i j r)
def decode (d : Int) (x : Nat) : Int := (x:Int)+1-d/2

variable {d h w z : Int} {c i j m : Nat} {r : Row}
theorem predict (ok : Scene d h c i j r w) : changeAt h c i j r=w := by
  obtain ⟨sep,_,_,_,seen,hwin⟩ := ok
  have e := seen (j+1)
  unfold apart at sep
  simp only [show j+1≠i+1 by omega,↓reduceIte] at e
  unfold changeAt value;unfold outcome at hwin;omega

theorem roundTrip (ok : Scene d h c i j r w) :
    send d h c i j r<count d h ∧ decode d (send d h c i j r)=w := by
  have p : possible d h w := ⟨c,i,j,book c r,ok⟩
  have bound := (sharp d h w).mp p
  unfold send;rw [predict ok]
  unfold within at bound
  unfold decode rank count;omega

theorem enough (d h : Int) (cap : count d h≤m) : usable d h m (send d h) := by
  constructor
  · intro c i j r w ok;exact Nat.lt_of_lt_of_le (roundTrip ok).1 cap
  intro c i j r s w z one two _ _ same
  have e := (roundTrip one).2
  rw [same,(roundTrip two).2] at e;exact e.symm

def ticket (d h : Int) (t : Nat) := original d h (decode d t)
theorem legal (_ld : 2≤d) (_lh : 2≤h) (lt : i<count d h) :
    within d h (decode d i) := by unfold count at lt;unfold within decode;omega

theorem realized (ld : 2≤d) (lh : 2≤h) (ok : within d h w) :
    Scene d h (toll d h) 1 4 (original d h w) w := by
  obtain ⟨a,b⟩ := winners ld lh ok
  have e : outcome (old d h w) (new d h w) 1 4=w := by
    change new d h w 5-old d h w 2=w;have := scores d h w;omega
  exact ⟨by unfold apart;omega,(valid ld lh ok).1,a,b,exactLog _ _ _,e⟩

theorem separate {tag : Encoder} (ld : 2≤d) (lh : 2≤h) (reads : usable d h m tag)
    (li : i<count d h) (lj : j<count d h)
    (same : tag (toll d h) 1 4 (ticket d h i)=tag (toll d h) 1 4 (ticket d h j)) : i=j := by
  have a := legal ld lh li;have b := legal ld lh lj
  have common := (inventory ld lh a).1.trans (inventory ld lh b).1.symm
  have score : value (toll d h) (ticket d h i) (1+1)=value (toll d h) (ticket d h j) (1+1) := by
    change old d h (decode d i) 2=old d h (decode d j) 2
    exact (scores d h _).2.2.1.trans (scores d h _).2.2.1.symm
  have eq := reads.2 _ _ _ _ _ _ _ (realized ld lh a) (realized ld lh b) common score same
  unfold decode at eq;omega

-- All possible changes have the same base reading. Reuse the genuine
-- elevator lower bound with every position in a single bin.
theorem needed (ld : 2≤d) (lh : 2≤h) (claim : priced d h m) : count d h≤m := by
  obtain ⟨tag,ok⟩ := claim
  let label (i : Fin (count d h)) : Fin m :=
    ⟨tag (toll d h) 1 4 (ticket d h i.val),ok.1 _ _ _ _ _ (realized ld lh (legal ld lh i.isLt))⟩
  have inj : Function.Injective label := by
    intro i j same
    exact Fin.ext (separate ld lh ok i.isLt j.isLt (congrArg Fin.val same))
  let read (_ : Nat) (y : Fin m) :=
    ((List.finRange (count d h)).find? (fun x => decide (label x=y))).map Fin.val |>.getD 0
  have flat : ElevatorBits.CanDecode (count d h) (count d h) m := by
    refine ⟨label,read,?_⟩
    intro i;unfold read
    cases e : (List.finRange (count d h)).find? (fun x => decide (label x=label i)) with
    | none =>
      have := List.find?_eq_none.mp e i (List.mem_finRange _)
      simp at this
    | some j =>
      have test := List.find?_some e
      have eq : j=i := inj (of_decide_eq_true test)
      rw [eq];rfl
  simpa using ElevatorBits.necessary flat

theorem price (d h : Int) (m : Nat) (ld : 2≤d) (lh : 2≤h) :
    priced d h m ↔ count d h≤m :=
  ⟨needed ld lh,fun cap => ⟨_,enough _ _ cap⟩⟩
end Swings
