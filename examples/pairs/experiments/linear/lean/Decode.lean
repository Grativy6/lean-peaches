import Skew
import Witnesses

namespace Roster

def ink (L h x y : Nat) :=
  if h%2=0 then band L (h/2) x y else skew L (h/2) x y
def code (d n x y : Nat) := ink (d+1) (height d n) x y
variable {d n h L x y a b j k s f g c : Nat}

theorem fits (pos : 0<h) (cap : h≤L) (x y : Nat) : ink L h x y<marks L h := by
  rw [ink];split
  · generalize eq : h/2=t
    rw [show h=2*t by omega];exact bandFits (by omega) (by omega) x y
  · generalize eq : h/2=t
    rw [show h=2*t+1 by omega];exact skewFits (by omega) x y

theorem ordered (cap : h≤L) (le : y≤b) (short : gap y b<h)
    (dist : gap x a+gap y b<L) (eq : ink L h x y=ink L h a b) : x=a ∧ y=b := by
  unfold ink at eq
  split at eq
  · exact bandSafe (by omega) (by omega) le (by omega) dist eq
  · exact skewSafe (by omega) le (by omega) dist eq

theorem separate (short : gap y b<height d n) (dist : gap x a+gap y b≤d)
    (same : code d n x y=code d n a b) : x=a ∧ y=b := by
  have cap : height d n≤d+1 := Nat.min_le_right _ _
  rcases Nat.le_total y b with le|le
  · exact ordered cap le short (by omega) same
  · have u : gap b y<height d n := by unfold gap at *;omega
    obtain ⟨r,t⟩ := ordered cap le u (x:=a) (a:=x) (by unfold gap at *;omega) same.symm
    exact ⟨r.symm,t.symm⟩

-- s and f are the visible sales and failures. g is the number of blanks.
-- A returned pair gives the lost sales and the hidden failures, in that order.
def agrees (d n s f g c j k : Nat) :=
  g<n ∧ f+g≤n ∧ j+g≤d ∧ k≤g ∧ code d n (s+j) (f+k)=c

theorem unique (one : agrees d n s f g c j k) (two : agrees d n s f g c a b) :
    j=a ∧ k=b := by
  obtain ⟨l,_,u,v,e⟩ := one
  obtain ⟨_,_,u',v',e'⟩ := two
  obtain ⟨p,q⟩ := separate (by unfold gap height;omega) (by unfold gap;omega) (e.trans e'.symm)
  omega

def options (d g : Nat) :=
  (List.range (d-g+1)).flatMap fun j => (List.range (g+1)).map fun k => (j,k)
def matchInk (d n s f c : Nat) (p : Nat × Nat) :=
  decide (code d n (s+p.1) (f+p.2)=c)
def decode (d n s f g c : Nat) :=
  if g<n ∧ f+g≤n ∧ g≤d then (options d g).find? (matchInk d n s f c) else none

theorem field : (j,k)∈options d g ↔ j≤d-g ∧ k≤g := by
  simp [options,List.mem_flatMap,List.mem_map,Nat.lt_succ_iff]

theorem correct (found : decode d n s f g c=some (j,k)) :
    agrees d n s f g c j k := by
  unfold decode at found;split at found
  · rename_i good
    obtain ⟨p,q⟩ := field.mp (List.mem_of_find?_eq_some found)
    have h := List.find?_some found
    exact ⟨good.1,good.2.1,by omega,q,of_decide_eq_true h⟩
  · contradiction

theorem reader : decode d n s f g c=some (j,k) ↔ agrees d n s f g c j k := by
  refine ⟨correct,fun ok => ?_⟩
  cases eq : decode d n s f g c with
  | none =>
    obtain ⟨l,t,u,v,matchCode⟩ := ok
    rw [decode,ite_eq_left (by omega)] at eq
    exact (List.find?_eq_none.mp eq (j,k) (field.mpr ⟨by omega,v⟩)
      (decide_eq_true matchCode)).elim
  | some p =>
    obtain ⟨a,b⟩ := p
    obtain ⟨rfl,rfl⟩ := unique (correct eq) ok
    rfl

theorem allHidden (d n s f c : Nat) : decode d n s f n c=none := by
  simp [decode]
end Roster
