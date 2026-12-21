import Triangle

/- Agreement 452. For the ending label 13, one order groups times
   (0,1), (2,3), ... and leaves 16 alone. The other leaves 0 alone.
   Equivalence of the integer bins is exactly address equality. -/
namespace Binning
open Blocks Arrival
variable {k n : Nat}

def bin (offset i : Nat) := (i+offset)/2

def matchesAt (B : Layout k n) (a : Fin k) (offset : Nat) :=
  ∀ i, i<n → (B.edge i=a ↔ bin offset i=bin offset (i+1))

theorem interval {B : Layout k n} {a g} (h : matchesAt B a g)
    {i j} (l : i≤j) (v : j≤n) :
    B.site i a=B.site j a ↔ bin g i=bin g j := by
  rw [Arrival.compare B a l v]
  constructor
  · intro p
    induction j with
    | zero =>
      have e := Nat.eq_zero_of_le_zero l
      subst i
      rfl
    | succ j ih =>
      by_cases e : i=j+1
      · rw [e]
      exact (ih (by omega) (by omega) (fun t u w => p t u (by omega))).trans
        ((h j v).mp (p j (by omega) (by omega)))
  · intro same t p q
    apply (h t (by omega)).mpr
    unfold bin at *
    omega

theorem bins {B : Layout k n} {a g} (h : matchesAt B a g)
    {i j} (l : i≤n) (v : j≤n) :
    B.site i a=B.site j a ↔ bin g i=bin g j := by
  by_cases p : i≤j
  · exact interval h p v
  exact (eq_comm.trans (interval h (by omega : j≤i) l)).trans eq_comm

def firstPlan := Alternation.alternate (k:=17) (by decide)
def secondPlan := ReversePlan.rev firstPlan 16

def first := Shared.layout (k:=17) (by decide) (Alternation.valid (by decide) 16)
def second := Shared.layout (k:=17) (by decide)
  (ReversePlan.allowed (Alternation.valid (by decide) 16))

theorem first_13 : matchesAt first 13 1 := by
  intro t p
  change firstPlan t=13 ↔ _
  unfold firstPlan Alternation.alternate bin
  split <;> simp [Alternation.hi,Alternation.lo,Fin.ext_iff] <;> omega

theorem second_13 : matchesAt second 13 0 := by
  intro t p
  change secondPlan t=13 ↔ _
  unfold secondPlan firstPlan ReversePlan.rev Alternation.alternate bin
  split <;> simp [Alternation.hi,Alternation.lo,Fin.ext_iff] <;> omega

theorem pair {B : Layout k n} {a g} (h : matchesAt B a g)
    {r f u v} (x : ClockPair.legal n r f) (y : ClockPair.legal n u v) :
    (B.site r a,B.site f a)=(B.site u a,B.site v a) ↔
    bin g r=bin g u ∧ bin g f=bin g v := by
  rw [Prod.mk.injEq,bins h x.1 y.1,
    bins h (Nat.le_trans x.2.1 x.1) (Nat.le_trans y.2.1 y.1)]

theorem image_zero (i j : Nat) :
    (∃ r f, ClockPair.legal 16 r f ∧ bin 0 r=i ∧ bin 0 f=j) ↔
    i≤8 ∧ j≤i := by
  simp only [bin,ClockPair.legal]
  constructor
  · rintro ⟨r,f,⟨a,b,c⟩,d,e⟩
    omega
  · rintro ⟨a,b⟩
    by_cases e : i=0
    · exact ⟨0,0,by omega⟩
    by_cases v : j=0
    · exact ⟨2*i,1,by omega⟩
    exact ⟨2*i,2*j,by omega⟩

theorem image_one (i j : Nat) :
    (∃ r f, ClockPair.legal 16 r f ∧ bin 1 r=i ∧ bin 1 f=j) ↔
    ClockPair.legal 8 i j := by
  simp only [bin,ClockPair.legal]
  constructor
  · rintro ⟨r,f,⟨a,b,c⟩,d,e⟩
    omega
  · rintro ⟨a,b,c⟩
    exact ⟨2*i,2*j,by omega⟩

end Binning
