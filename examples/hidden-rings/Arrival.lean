import LateForce

/- Arrival from the first gap through the entire infinite future.
   Require whole cases and genuine coverage. No fixed-prefix
   assumption is needed on the negative side. -/
noncomputable section
namespace Arrival
open GapWord Pattern Hidden Actual Camera TwoEnds HiddenPolicy Continuations
open Precision WindowPeriod Align Redirect
variable {n k m D : ℕ} {w : Rates}

def possible (k m n : ℕ) (w : Rates) (D : ℕ) :=
  ∃ μ, compatible n w (n+1) D μ ∧ reads (n+2) μ ∧ agreesAfter k m μ w

theorem first (a : present w (n+1) D) (l : k≤n) (pos : 0<m) :
    possible k m n w D ↔ Nat.Prime (n+2) ∨ (m+1)*longest (n+2)≤k := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [← Precision.exact_start (b:=b) a l]
  constructor
  · rintro ⟨μ,c,x,h⟩
    exact (DatePrice.sharp a l).mpr (DatePrice.needed (to_tape l h) l a.2.2.2 x)
  rintro ⟨μ,c,x,h,q⟩
  exact ⟨_,c,x,from_tape l h q⟩

theorem prime (a : present w (n+1) D) (p : Nat.Prime (n+2)) :
    possible k m n w D :=
  ⟨weight w,regular a (by omega),(Quantifiers.canonical_read a (by omega)).mpr p,
    fun _ _ => rfl⟩

theorem odd_of_success (a : present w (n+1) D) (comp : ¬Nat.Prime (n+2)) (u : possible k m n w D) :
    (n+2)%2=1 := by
  obtain ⟨μ,⟨h,_,_⟩,r,_⟩ := u
  have t : n+2≠2 := fun e => comp (e.symm ▸ Nat.prime_two)
  by_contra z
  exact TwiceAround.even_obstacle h a.1 a.2.2.2 (by omega) (by omega) r

theorem before_last (a : present w (n+1) D) (comp : ¬Nat.Prime (n+2)) (pos : 0<m) :
    possible (n+1) m n w D ↔ m+1<(n+2).minFac := by
  constructor
  · rintro ⟨μ,_,r,g⟩
    exact LateForce.penultimate comp a g r
  intro t
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨μ,h,r,g,l⟩ := (latest (b:=b) a comp).mpr t
  exact ⟨_,h,r,LateRead.forward (by omega) (from_tape le_rfl g l)⟩

theorem after_last (a : present w (n+1) D) (comp : ¬Nat.Prime (n+2)) (len : n+2≤k) :
    possible k m n w D ↔ (n+2)%2=1 ∧
      (m<(n+2).minFac ∨ w k (n+2)=0 ∧ m=(n+2).minFac) := by
  constructor
  · intro u
    have o := odd_of_success a comp u
    obtain ⟨μ,⟨h,_,_⟩,r,g⟩ := u
    exact ⟨o,LateForce.after comp a len h g r⟩
  rintro ⟨odd,g⟩
  let b := (n+2).minFac-3
  have low : 3≤(n+2).minFac := by
    have t := (Nat.minFac_prime (by omega : n+2≠1)).two_le
    have d := Nat.minFac_dvd (n+2)
    by_contra! z
    rw [show (n+2).minFac=2 by omega] at d
    have := Nat.mod_eq_zero_of_dvd d
    omega
  have avail := (latest (b:=b) a comp).mpr (by unfold b;omega)
  have full0 := (DatePrice.sharp a le_rfl).mp avail
  obtain ⟨c,v,t,y⟩ := cut full0
  have h := WindowDeal.sound v t odd
  have f := Tape.invariant h w (Activity.net v t odd le_rfl v y)
  have cam := from_tape le_rfl f (Redirect.past h)
  have e : m≤b+1+1 ∨ w k (n+2)=0 ∧ m≤b+1+2 := by
    unfold b
    rcases g with q|⟨z,q⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨z,by omega⟩
  exact ⟨_,⟨keeps a.1 h,Redirect.units h a.2.1,split_works h a.2.2.2⟩,
    Movie.avoids h (WindowDeal.reject v t odd) w,SilentBranch.bridge a.1 h len cam e⟩

end Arrival
