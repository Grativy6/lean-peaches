import LastPair

/- An equivalence for all devices in the model. Two records can
   determine the beginning of the final run, or one fixed pair of
   histories collides under every recorder that respects the caps. -/
namespace TwoViews
open Meter Capacity
variable {k n : Nat}

def sufficient (D E : Device k n) :=
  ∃ f : Nat → Nat → Nat, ∀ a h, List.length h=n →
    f (D.out (a::h)) (E.out (a::h)) = Arrival.since a h

def pair (n : Nat) (c : Fin k → Nat) :=
  ∃ D E : Device k n, fits D c ∧ fits E c ∧ sufficient D E

theorem sharp (hk : 2≤k) (n : Nat) (c : Fin k → Nat) :
    pair n c ↔ feasible n c ∧ ∀ a, n+2 ≤ 2*c a := by
  constructor
  · rintro ⟨D,E,p,q,f,v⟩
    have ok := necessity hk p
    refine ⟨ok,?_⟩
    intro a
    apply Nat.le_of_not_gt
    intro low
    have big : n < 2*demand n c a := by unfold demand;omega
    obtain ⟨x,y,u,w,ne,all⟩ := LastPair.universal hk big ok
    have h := v a x u
    rw [all D p,all E q,v a y w] at h
    exact ne h.symm
  · rintro ⟨ok,b⟩
    have share : ∀ i, 2*demand n c i ≤ n := by
      intro i
      have := b i
      unfold demand
      omega
    obtain ⟨s,r,l,g,h,u,e⟩ := Twin.pair hk ok.1 share
    let B := Compact.layout hk l
    let C := Compact.layout hk g
    refine ⟨Print.device B,Print.device C,?_,?_,
      (Reading.clock hk B C).mp ((Reading.joint_iff B C).mpr e)⟩
    · rw [Print.budget]
      intro i
      have v := h i
      unfold demand at v
      change n+1 ≤ c i + Turns.uses s n i
      omega
    · rw [Print.budget]
      intro i
      have v := u i
      unfold demand at v
      change n+1 ≤ c i + Turns.uses r n i
      omega

theorem alternative (hk : 2≤k) {c : Fin k → Nat} (ok : feasible n c) :
    pair n c ∨
      ∃ a, ∃ x y : List (Fin k), x.length=n ∧ y.length=n ∧
        Arrival.since a x ≠ Arrival.since a y ∧
        ∀ D : Device k n, fits D c → D.out (a::x) = D.out (a::y) := by
  by_cases protect : ∃ a, n < 2*demand n c a
  · obtain ⟨a,p⟩ := protect
    exact Or.inr ⟨a,LastPair.universal hk p ok⟩
  left
  apply (sharp hk n c).mpr
  refine ⟨ok,?_⟩
  intro a
  have h := Nat.le_of_not_gt (fun p : n < 2*demand n c a => protect ⟨a,p⟩)
  unfold demand at h
  omega

theorem seventeen {c : Fin 17 → Nat} (p : feasible 16 c) : pair 16 c := by
  apply (sharp (by decide) _ _).mpr
  refine ⟨p,?_⟩
  intro a
  have v := p.2 a
  unfold demand at v
  omega

theorem sixteen {c : Fin 17 → Nat} (p : feasible 15 c) :
    pair 15 c ↔ ∀ a, 9≤c a := by
  rw [sharp (by decide),and_iff_right p]
  constructor <;> intro u a <;> have := u a <;> omega

theorem cost_452 (hk : 4≤k) (q : Nat) :
    let s := Alternation.alternate hk
    let r := ReversePlan.rev s (2*q)
    Turns.uses r (2*q) = Turns.uses s (2*q) ∧
    ∀ t, t<2*q → r t ≠ s t := by
  dsimp only
  refine ⟨ReversePlan.same _ _,?_⟩
  intro t p
  have g := Alternation.different hk
  unfold ReversePlan.rev Alternation.alternate
  split <;> split <;> omega

end TwoViews
