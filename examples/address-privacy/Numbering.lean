import Bins

/- Enumerate all vectors of k bounded nonnegative integers with
   prescribed sum t, in ascending lexicographic order. -/
namespace Numbering
open Counts Bins

variable {k cap t : Nat}

def prepend (a : Nat) (u : Fin k → Nat) : Fin (k+1) → Nat :=
  Fin.cases (motive:=fun _ => Nat) a u

def rest (v : Fin (k+1) → Nat) (i : Fin k) := v i.succ

theorem tail_head (a : Nat) (u : Fin k → Nat) :
    rest (prepend a u) = u := by
  funext i
  simp [prepend,rest]

theorem split_sum (v : Fin (k+1) → Nat) :
    total v = v 0 + total (rest v) := by
  simp only [total,List.finRange_succ,List.map_cons,List.map_map,List.sum_cons]
  rfl

def allowed (cap t : Nat) (v : Fin k → Nat) :=
  total v=t ∧ ∀ i, v i ≤ cap

theorem pieces {v : Fin (k+1) → Nat} :
    allowed cap t v ↔ v 0 ≤ cap ∧ v 0 ≤ t ∧ allowed cap (t-v 0) (rest v) := by
  simp only [allowed,split_sum v]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨h 0,by omega,by omega,fun i => h i.succ⟩
  · rintro ⟨p,q,e,h⟩
    refine ⟨by omega,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact p
    | succ i => exact h i

def rank (cap : Nat) : (k t : Nat) → (Fin k → Nat) → Nat
  | 0,_,_ => 0
  | k+1,t,v => cut (width cap k t) (v 0) + rank cap k (t-v 0) (rest v)

theorem inside {v : Fin k → Nat} (p : allowed cap t v) :
    rank cap k t v < ways cap k t := by
  induction k generalizing t with
  | zero =>
    have e : t=0 := by
      rw [← p.1]
      rfl
    simp [e,ways,rank]
  | succ k ih =>
    obtain ⟨l,q,u⟩ := pieces.mp p
    have bound := ih u
    have le := ordered (width cap k t) (i:=v 0+1) (j:=cap+1) (by omega)
    rw [cut,width,ite_eq_left q] at le
    rw [rank,next]
    omega

theorem unique {v w : Fin k → Nat} (p : allowed cap t v) (q : allowed cap t w)
    (e : rank cap k t v = rank cap k t w) : v=w := by
  induction k generalizing t with
  | zero => funext i;exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨_,l,a⟩ := pieces.mp p
    obtain ⟨_,m,b⟩ := pieces.mp q
    have x : rank cap k (t-v 0) (rest v) < width cap k t (v 0) := by
      rw [width,ite_eq_left l]
      exact inside a
    have y : rank cap k (t-w 0) (rest w) < width cap k t (w 0) := by
      rw [width,ite_eq_left m]
      exact inside b
    rw [rank,rank] at e
    obtain ⟨f,g⟩ := separated x y e
    rw [← f] at b g
    have h := ih a b g
    funext i
    cases i using Fin.cases with
    | zero => exact f
    | succ i => exact congrFun h i

theorem onto {z} (p : z < ways cap k t) :
    ∃ v : Fin k → Nat, allowed cap t v ∧ rank cap k t v=z := by
  induction k generalizing z t with
  | zero =>
    rw [ways] at p
    split at p
    · rename_i e
      subst t
      exact ⟨Fin.elim0,⟨rfl,fun i => Fin.elim0 i⟩,by rw [rank];omega⟩
    omega
  | succ k ih =>
    rw [next] at p
    obtain ⟨i,u,l,h⟩ := locate p
    have v : i ≤ t := by
      apply Nat.le_of_not_gt
      intro fail
      rw [width,ite_eq_right (by omega)] at h
      omega
    rw [width,ite_eq_left v] at h
    obtain ⟨tail,ok,g⟩ := ih (z:=z-cut (width cap k t) i) (t:=t-i) (by omega)
    refine ⟨prepend i tail,pieces.mpr ?_,?_⟩
    · rw [tail_head,show prepend i tail 0=i by simp [prepend]]
      exact ⟨by omega,v,ok⟩
    · rw [rank,tail_head,show prepend i tail 0=i by simp [prepend],g]
      omega

end Numbering
