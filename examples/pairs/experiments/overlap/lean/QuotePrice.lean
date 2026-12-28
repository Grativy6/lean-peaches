import TightWalk
import Shortest
namespace Shared
open Logbook
abbrev Form := Nat → Arc
abbrev Names := LineItems.View
abbrev Rivals := Nat → Sections.Setting
abbrev Test := Nat → Bool
def pick (t k : Nat) (f : Form) (v : Names) : Report :=
  ((List.range k).filter (fun a => decide (v a<t))).map (fun a => f (v a))
def buys (t k : Nat) (f : Form) (v : Names) (n : Nat) (test : Test) :=
  ∀ u, fits (pick t k f v) u → test (Sections.before u n)=true
def price (t : Nat) (f : Form) (n : Nat) (test : Test) (p : Nat) :=
  (∃ v, buys t p f v n test) ∧ ∀ k v, buys t k f v n test → p≤k

def failure (f : Form) (b : Rivals) (i x : Nat) :=
  let (l,r,a,c) := f x
  !(decide (a≤Sections.tally l r (b i)) && decide (Sections.tally l r (b i)≤c))

def each (k : Nat) (p : Nat → Bool) := (List.range k).all p
def packet (t m : Nat) (f : Form) (b : Rivals) (n : Nat) (test : Test) :=
  each m fun i => !(test (Sections.before (b i) n)) &&
    each m fun j => each t fun x =>
      !(failure f b i x) || !(failure f b j x) || decide (i=j)

variable {n t k m p q z : Nat} {f : Form} {b : Rivals} {v : Names} {test : Test}
theorem eachAt {g : Nat → Bool} (h : each k g=true) {i} (hi : i<k) : g i=true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem agreement (i : Nat) :
    LineItems.FitsView t k (failure f b) v i ↔ fits (pick t k f v) (b i) := by
  constructor
  · intro ok l r a c inList
    obtain ⟨j,hr,e⟩ := List.mem_map.mp inList
    obtain ⟨jlt,xlt⟩ := List.mem_filter.mp hr
    have h : failure f b i (v j)=false :=
      ok _ (List.mem_range.mp jlt) (of_decide_eq_true (p:=v j<t) xlt)
    simpa [failure,e] using h
  · intro valid j hj hx
    have mem : f (v j)∈pick t k f v :=
      List.mem_map.mpr ⟨j,List.mem_filter.mpr
        ⟨List.mem_range.mpr hj,decide_eq_true hx⟩,rfl⟩
    rcases eq:f (v j) with ⟨l,r,a,c⟩
    rw [eq] at mem
    change failure f b i (v j)=false
    simpa [failure,eq] using valid l r a c mem

theorem away (h : packet t m f b n test=true) :
    LineItems.Apart t m (failure f b) := by
  intro i j x hi hj hx mi mj
  have h1 := (Bool.and_eq_true _ _).mp (eachAt h hi)
  have h2 := eachAt (eachAt h1.2 hj) hx
  change failure f b i x=true at mi
  change failure f b j x=true at mj
  change i=j
  simpa only [mi,mj,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h2

theorem cost (h : packet t m f b n test=true) (win : buys t k f v n test) : m≤k := by
  apply Nat.le_of_not_gt
  intro cheap
  obtain ⟨i,hi,g⟩ := LineItems.disjoint_law t m k _ cheap (away h) v
  have wrong := ((Bool.and_eq_true _ _).mp (eachAt h hi)).1
  have right := win _ ((agreement i).mp g)
  simp [right] at wrong

theorem cashier (h : packet t m f b n test=true) (win : buys t m f v n test) :
    price t f n test m :=
  ⟨⟨v,win⟩,fun _ _ ok => cost h ok⟩

-- Omit one named line by replacing it with a true empty reading.
def mute (f : Form) (x : Nat) : Form := fun j => if j=x then (0,0,0,0) else f j
def must (t k : Nat) (f : Form) (n : Nat) (test : Test) (x : Nat) :=
  ∀ v, buys t k f v n test → ∃ j, j<k ∧ v j=x
theorem required {x : Nat} (h : packet t (k+1) (mute f x) b n test=true) :
    must t k f n test x := by
  intro v win
  apply Classical.byContradiction
  intro skip
  have weaker : buys t k (mute f x) v n test := by
    intro u ok;apply win u
    intro l r a c mem
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
    have ne : v j≠x := fun e => skip ⟨_,List.mem_range.mp (List.mem_filter.mp hj).1,e⟩
    exact ok _ _ _ _ (List.mem_map.mpr ⟨j,hj,by simpa [mute,ne] using eq⟩)
  have := cost h weaker;omega

def hi (a x : Nat) := decide (x≤a)
def lo (a x : Nat) := decide (a≤x)
def tie (a x : Nat) := decide (x=a)
theorem ratio {a : Nat} (up : price t f n (hi a) p) (down : price t f n (lo a) q)
    (joint : price t f n (tie a) z) :
    p≤z ∧ q≤z ∧ p+q≤2*z := by
  obtain ⟨v,h⟩ := joint.1
  have u := up.2 _ v (fun w fit => by
    have e : Sections.before w n=a := of_decide_eq_true (h w fit)
    simp [hi,e])
  have l := down.2 _ v (fun w fit => by
    have e : Sections.before w n=a := of_decide_eq_true (h w fit)
    simp [lo,e])
  omega
end Shared
