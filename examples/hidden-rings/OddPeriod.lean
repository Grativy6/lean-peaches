import Actual

/- In every mixed periodic word of odd length, there are at least
   three repetitions. Find a fixed earlier change and two still
   earlier, opposite bits. They can trade places without altering
   either clock. The last bit in this indexing is chronologically
   the first gap. -/
namespace OddPeriod
open RingJob Selection Alias RingDistance Finset
variable {h : ℕ} [NeZero h] {x y : Word h}

def bad (x : Word h) := marked x ∧ ¬free x

theorem triple (odd : h%2=1) (p : bad x) : 3≤(sym x).card := by
  have u := at_least_two p.2
  have d := Nat.dvd_trans (bounded x) (Nat.gcd_dvd_left _ _)
  by_contra! fail
  have eq : (sym x).card=2 := by omega
  rw [eq] at d
  have := Nat.mod_eq_zero_of_dvd d
  omega

theorem apart (odd : h%2=1) (p : bad x) (q : bad y) (ne : x≠y) :
    3≤distance x y :=
  le_trans (le_min (triple odd p) (triple odd q)) (lower ne)

theorem first_shift (p : marked x) {s} (e : s∈sym x) : s.val≠1 := by
  intro u
  have g := fixes.mp e
  obtain ⟨j,no⟩ := p.2
  have v := Travel.visited g j.val
  rw [u,Nat.one_mul,Fin.natCast_eq_mk j.isLt] at v
  exact Bool.noConfusion (no.symm.trans (v.trans p.1))

theorem short (odd : h%2=1) (b : bad x) :
    ∃ s∈sym x, 2≤s.val ∧ 2*s.val<h := by
  have e : ∃ z, move x z=x ∧ z≠0 := by
    by_contra! no
    exact b.2 (fun s u => no _ u)
  obtain ⟨a,u,q⟩ := e
  have pos : 0<a.val := Nat.pos_of_ne_zero (fun g => q (Fin.ext g))
  have f := fixes.mpr u
  by_cases l : 2*a.val<h
  · have t := first_shift b.1 f
    exact ⟨a,f,by omega,l⟩
  have m : -a∈sym x := by simpa using Alias.diff (origin x) f
  have z := first_shift b.1 m
  have eq : (-a).val=h-a.val := by rw [Fin.val_neg,ite_eq_right q]
  exact ⟨-a,m,by omega,by omega⟩

theorem witnesses (odd : h%2=1) (b : bad x) :
    ∃ s i j : Fin h, 2≤s.val ∧ s.val<i.val ∧ s.val<j.val ∧
      x s=true ∧ x i=true ∧ x j=false := by
  obtain ⟨s,m,l,u⟩ := short odd b
  have yes := Alias.yes b.1 m
  have back : -s∈sym x := by simpa using Alias.diff (origin x) m
  have ne : s≠0 := fun q => by rw [q,Fin.val_zero] at l;omega
  have right : s.val<(-s).val := by rw [Fin.val_neg,ite_eq_right ne];omega
  obtain ⟨j,no⟩ := b.1.2
  by_cases far : s.val<j.val
  · exact ⟨s,-s,j,l,right,far,yes,Alias.yes b.1 back,no⟩
  have pos : 0<j.val := by
    by_contra! bad
    have g : j=0 := Fin.ext (by rw [Fin.val_zero];omega)
    rw [g,b.1.1] at no
    contradiction
  have next : s.val<(s+j).val := by
    rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨s,-s,s+j,l,right,next,yes,Alias.yes b.1 back,(congrFun (fixes.mp m) j).trans no⟩

/-- One endpoint of every swap can be fixed in advance. This makes
    the later map from bad inputs to good partners injective. -/
theorem partner (odd : h%2=1) (b : bad x) :
    ∃ s i : Fin h, 2≤s.val ∧ s.val<i.val ∧ x s=true ∧
      x i ≠ x ⟨h-1,by have := NeZero.ne h;omega⟩ := by
  obtain ⟨s,i,j,l,r,u,on,a,d⟩ := witnesses odd b
  let last : Fin h := ⟨h-1,by omega⟩
  change ∃ s i : Fin h, 2≤s.val ∧ s.val<i.val ∧ x s=true ∧ x i ≠ x last
  cases e : x last with
  | true => exact ⟨s,j,l,u,on,by rw [d];decide⟩
  | false => exact ⟨s,i,l,r,on,by rw [a];decide⟩

end OddPeriod
