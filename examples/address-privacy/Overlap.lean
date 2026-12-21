import Round

/- Two representations can recover the entire run-start clock
   from one minimal profile precisely when no label holds a strict
   majority of its joins. Otherwise even all representations fail. -/
namespace Overlap
open Counts Turns Round Reading Frontier
variable {k n : Nat}

def shift (s : Nat → Fin k) (n t : Nat) :=
  if t+1<n then s (t+1) else s 0

theorem rotation {s : Nat → Fin k} (ok : loop s n) :
    legal (shift s n) n ∧ uses (shift s n) n=uses s n ∧
    ∀ t, t<n → s t ≠ shift s n t := by
  have dif : ∀ t, t<n → s t ≠ shift s n t := by
    intro t h
    rw [shift]
    split
    · exact ok.1 _ (by assumption)
    rw [show t=n-1 by omega]
    exact ok.2 (by omega)
  refine ⟨?_,?_,dif⟩
  · intro t h
    rw [shift,ite_eq_left h]
    exact dif (t+1) h
  cases n with
  | zero => rfl
  | succ n =>
    have e : ∀ t, t<n → shift s (n+1) t=s (t+1) := fun t p => ite_eq_left (by omega)
    funext a
    rw [uses]
    change uses (shift s (n+1)) n a + unit (shift s (n+1) n) a = _
    rw [Turns.agree (r:=fun i => s (i+1)) e,shift,ite_eq_right (by omega),ReversePlan.front]

theorem forced_last {s : Nat → Fin k} (p : legal s n) (a)
    (most : n < 2*uses s n a) : 0<n ∧ s (n-1)=a := by
  cases n with
  | zero => simp [uses] at most
  | succ n =>
    have l := Turns.spaced (s:=s) (n:=n) (fun i h => p i (by omega)) a
    have g : s n=a := by
      apply Classical.byContradiction
      intro ne
      rw [uses] at most
      simp [Counts.unit,Ne.symm ne] at most
      omega
    exact ⟨by omega,by rwa [Nat.add_sub_cancel]⟩

def follows (B : Blocks.Layout k n) (c : Fin k → Nat) :=
  Meter.fits (Print.device B) c

theorem exact_deficits (hk : 2≤k) {c : Fin k → Nat} (p : minimal n c)
    {B : Blocks.Layout k n} (q : follows B c) : uses B.edge n=Capacity.demand n c := by
  have h := (Print.budget B c).mp q
  symm
  apply Counts.same
  · intro i
    have v := h i
    unfold Capacity.demand
    omega
  rw [Turns.sum]
  exact ((minimal_iff hk _ _).mp p).2.2

theorem two_copies (hk : 2≤k) {c : Fin k → Nat} (p : minimal n c) :
    (∃ B C : Blocks.Layout k n, follows B c ∧ follows C c ∧ combined B C) ↔
      ∀ a, 2*Capacity.demand n c a ≤ n := by
  constructor
  · rintro ⟨B,C,u,v,h⟩ a
    apply Nat.le_of_not_gt
    intro heavy
    have b : n < 2*uses B.edge n a := by rwa [exact_deficits hk p u]
    have d : n < 2*uses C.edge n a := by rwa [exact_deficits hk p v]
    obtain ⟨pos,x⟩ := forced_last (Blocks.spaced B hk) a b
    have y := (forced_last (Blocks.spaced C hk) a d).2
    exact (joint_iff B C).mp h (n-1) (by omega) (x.trans y.symm)
  · intro price
    obtain ⟨s,v,q⟩ := tighten hk p.1
    have e := p.2 _ (realized v).1 q
    have cost : uses s n=Capacity.demand n c := by rw [← e,inverse]
    obtain ⟨w,g,u⟩ := circular v (by rw [cost];exact price)
    obtain ⟨h,y,ne⟩ := rotation g
    refine ⟨Compact.layout hk g.1,Compact.layout hk h,?_,?_,(joint_iff _ _).mpr ne⟩
    · rw [follows,Print.budget]
      intro a
      change n+1 ≤ c a + uses w n a
      rw [u,cost,Capacity.demand]
      omega
    · rw [follows,Print.budget]
      intro a
      change n+1 ≤ c a + uses (shift w n) n a
      rw [y,u,cost,Capacity.demand]
      omega

theorem every_even (hk : 2≤k) {c : Fin k → Nat} (p : minimal n c) (e : n%2=0) :
    ∃ B C : Blocks.Layout k n, follows B c ∧ follows C c ∧ combined B C := by
  apply (two_copies hk p).mpr
  intro a
  have v := p.1.2 a
  omega

/-- A shared collision even when the family contains every legal
    block layout meeting c. Two real histories, one under each time. -/
theorem all_fail (hk : 2≤k) {c : Fin k → Nat} (p : minimal n c)
    {a} (heavy : n < 2*Capacity.demand n c a) :
    ∃ x y : List (Fin k), x.length=n ∧ y.length=n ∧ Arrival.since a x ≠ Arrival.since a y ∧
      ∀ B : Blocks.Layout k n, follows B c → Print.emit B (a::x) = Print.emit B (a::y) := by
  have pos : 0<n := by
    have l := Counts.part (Capacity.demand n c) a
    have u := p.1.1
    omega
  obtain ⟨l,e⟩ := Arrival.test_pair hk a (show n-1≤n by omega)
  obtain ⟨r,f⟩ := Arrival.test_pair hk a (Nat.le_refl n)
  refine ⟨_,_,l,r,by rw [e,f];omega,?_⟩
  intro B u
  have most : n < 2*uses B.edge n a := by rwa [exact_deficits hk p u]
  have v := (forced_last (Blocks.spaced B hk) a most).2
  have h := (Arrival.neighbor B a (show n-1<n by omega)).mpr v
  rw [show n-1+1=n by omega] at h
  rwa [Arrival.value,Arrival.value,e,f]

end Overlap
