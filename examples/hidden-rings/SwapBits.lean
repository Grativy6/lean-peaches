import OddPeriod

/- A local permutation of an older pair of bits preserves both
   public readings. The two newest bits are left alone. -/
namespace SwapBits
open GapWord Actual
variable {n i j s : ℕ} {p q : Word} {e : Bool}

def bit (p : Word) (i : ℕ) := (p[i]?).getD false
def exchange (p : Word) (i j : ℕ) := (p.set i (bit p j)).set j (bit p i)

theorem size (p i j) : (exchange p i j).length=p.length := by simp [exchange]

theorem before (a : p[s]?=some true) (l : s<i) (b : Bool) :
    last (p.set i b)=last p := by
  induction p generalizing s i with
  | nil => simp at a
  | cons head tail ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases head with
      | true => simp [last]
      | false =>
        cases s with
        | zero => simp at a
        | succ s =>
          rw [List.getElem?_cons_succ] at a
          simp [last,ih a (show s<i by omega)]

theorem keep_last (a : p[s]?=some true) (l : s<i) (m : s<j) :
    last (exchange p i j)=last p := by
  have r : (p.set i (bit p j))[s]?=some true := by
    rw [List.getElem?_set,ite_eq_right (by omega : i≠s)]
    exact a
  exact (before r m _).trans (before a l _)

theorem get (u : i<p.length) : bit p i=p[i] := by simp [bit,u]

theorem keep_count (l : i<p.length) (r : j<p.length)
    (diff : bit p i≠bit p j) : changes (exchange p i j)=changes p := by
  have ne : i≠j := by intro eq; subst j; contradiction
  have v : j<(p.set i (bit p j)).length := by rwa [List.length_set]
  have prev : (p.set i (bit p j))[j]=bit p j := by
    rw [List.getElem_set,ite_eq_right ne]
    exact (get r).symm
  rw [gap_count,gap_count,exchange,List.count_set v,prev,List.count_set l,← get l]
  cases e : bit p i <;> cases f : bit p j <;> simp [e,f] at diff ⊢
  have t : true∈p := by rw [← e,get l];exact List.getElem_mem l
  have c := List.count_pos_iff.mpr t
  omega

theorem fixed {a : ℕ} (l : a≠i) (r : a≠j) :
    bit (exchange p i j) a=bit p a := by
  simp [exchange,bit,Ne.symm l,Ne.symm r]

theorem changed (r : j<p.length) : bit (exchange p i j) j=bit p i := by
  unfold exchange bit
  rw [List.getElem?_set,ite_eq_left rfl,ite_eq_left (by rwa [List.length_set])]
  rfl

def wrap (n : ℕ) (e : Bool) (p : Word) : RingJob.Word (n+2) :=
  indexed (n+2) (true::e::p)

theorem inject (u : p.length=n) (v : q.length=n)
    (h : wrap n e p=wrap n e q) : p=q := by
  have lp : (true::e::p).length=n+2 := by simp [u]
  have lq : (true::e::q).length=n+2 := by simp [v]
  have g := congrArg List.ofFn h
  rw [wrap,wrap,pack lp,pack lq] at g
  simpa using g

theorem value (e : Bool) (p : Word) {z : Fin (n+2)} (l : 2≤z.val) :
    wrap n e p z=bit p (z.val-2) := by
  have eq : z.val=(z.val-2)+1+1 := by omega
  unfold wrap indexed
  rw [eq,List.getElem?_cons_succ,List.getElem?_cons_succ]
  rfl

theorem front (e : Bool) (p q : Word) (z : Fin (n+2)) (l : z.val<2) :
    wrap n e p z=wrap n e q z := by
  unfold wrap indexed
  rcases (show z.val=0 ∨ z.val=1 by omega) with h|h <;> rw [h] <;> rfl

def lastPos (n : ℕ) : Fin (n+2) := ⟨n+1,by omega⟩

def near (n : ℕ) (e : Bool) (p q : Word) :=
  wrap n e p (lastPos n) ≠ wrap n e q (lastPos n) ∧
  ∃ a, ∀ j, j≠a → j≠lastPos n → wrap n e p j=wrap n e q j

/-- Any repeated mixed word of odd length has a neighbor in the
    same parent clock cell. One of the differences is always gap 1. -/
theorem find (odd : (n+2)%2=1) (len : p.length=n) (bad : OddPeriod.bad (wrap n e p)) :
    ∃ q : Word, q.length=n ∧ clocks q=clocks p ∧ near n e p q := by
  obtain ⟨u,v,a,b,on,d⟩ := OddPeriod.partner odd bad
  have r : 2≤(lastPos n).val := by simp only [lastPos];omega
  have y : 2≤v.val := by omega
  have ne : v ≠ lastPos n := fun h => d (congrArg (wrap n e p) h)
  have z : v.val ≠ n+1 := fun g => ne (Fin.ext g)
  have l : u.val-2 < v.val-2 := by omega
  have m : u.val-2 < (lastPos n).val-2 := by simp only [lastPos];omega
  have t : (lastPos n).val-2<p.length := by simp only [lastPos];omega
  have k : v.val-2<p.length := by omega
  have hit : p[u.val-2]?=some true := by
    rw [value e p a,get (by omega)] at on
    rw [List.getElem?_eq_getElem (by omega),on]
  have diff : bit p (v.val-2) ≠ bit p ((lastPos n).val-2) := by
    rw [← value e p y,← value e p r]
    exact d
  refine ⟨exchange p (v.val-2) ((lastPos n).val-2),?_,?_,?_⟩
  · rwa [size]
  · rw [clocks,clocks,keep_last hit l m,keep_count k t diff]
  refine ⟨?_,v,?_⟩
  · rw [value e _ r,value e _ r,changed t]
    exact diff.symm
  intro j e₁ e₂
  by_cases g : j.val<2
  · exact front e p _ j g
  have x : j.val≠v.val := fun h => e₁ (Fin.ext h)
  have xx : j.val ≠ (lastPos n).val := fun h => e₂ (Fin.ext h)
  rw [value e _ (by omega),value e _ (by omega),fixed (by omega) (by omega)]

end SwapBits
