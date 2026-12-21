import Duration
import PaceMeaning
import Mathlib.Data.Nat.Prime.Basic

/- A change can be invisible at offset c exactly when the new
   count and the last waiting time multiply to H+c and still fit
   in the actual history. Replacing the clock changes the test. -/
namespace StartDate
open Pace Duration
variable {t c n : ℕ}

theorem pair :
    ¬clear (offset c) t ↔
    ∃ m z : ℕ, 2≤m ∧ 2≤z ∧ m+z≤t+2 ∧ t+1+c=m*z := by
  constructor
  · intro p
    unfold clear at p
    push Not at p
    obtain ⟨r,f,g,h⟩ := p
    have a := (same g c).mp h
    obtain ⟨l,u,v,w⟩ := g
    have e : (f+1)*(t+1-r)=t+1+c := by
      rw [Nat.mul_sub]
      apply Nat.sub_eq_of_eq_add
      nlinarith
    have y : 2≤t+1-r := by
      by_contra! bad
      rw [show t+1-r=1 by omega,mul_one] at e
      omega
    exact ⟨f+1,t+1-r,by omega,y,by omega,e.symm⟩
  rintro ⟨m,z,l,a,b,g⟩ q
  let r := t+1-z
  let f := m-1
  have u : armed t r f := by unfold armed f r;omega
  apply q r f u
  apply (same u c).mpr
  have x : m=f+1 := by unfold f;omega
  have y : r+z=t+1 := by unfold r;omega
  rw [x] at g
  nlinarith

theorem shift (l : 2≤t) (small : c≤t) :
    clear (offset c) t ↔ Nat.Prime (t+1+c) := by
  rw [← not_iff_not,pair,Nat.not_prime_iff_exists_dvd_lt (by omega : 2≤t+1+c)]
  constructor
  · rintro ⟨m,z,x,y,_,e⟩
    exact ⟨m,⟨z,e⟩,x,by nlinarith⟩
  rintro ⟨m,⟨z,e⟩,x,j⟩
  have y : 2≤z := by
    by_contra! g
    rcases (show z=0 ∨ z=1 by omega) with u|u <;> rw [u] at e <;> omega
  exact ⟨m,z,x,y,by nlinarith,e⟩

theorem origin_too_far (p : Nat.Prime (t+1)) :
    clear (offset (t+1)) t ∧ ¬Nat.Prime (t+1+(t+1)) := by
  constructor
  · by_contra fail
    obtain ⟨m,z,x,y,s,e⟩ := pair.mp fail
    have d : t+1∣m*z := by rw [← e];exact dvd_add (dvd_refl _) (dvd_refl _)
    rcases p.dvd_mul.mp d with g|g
    · have := Nat.le_of_dvd (by omega : 0<m) g;omega
    have := Nat.le_of_dvd (by omega : 0<z) g;omega
  intro r
  have := p.two_le
  exact (Nat.prime_def_lt'.mp r).2 (t+1) (by omega) (by omega) (dvd_add (dvd_refl _) (dvd_refl _))

/-- Each must work alone, as opposed to using either indication
    for each particular event. -/
theorem never_both (l : 2≤t) :
    ¬(clear (offset 0) t ∧ clear (offset 1) t) := by
  rintro ⟨a,b⟩
  have x := (shift l (by omega : 0≤t)).mp a
  have y := (shift l (by omega : 1≤t)).mp b
  by_cases e : 2∣t+1
  · exact (Nat.prime_def_lt'.mp x).2 2 (by omega) (by omega) e
  exact (Nat.prime_def_lt'.mp y).2 2 (by omega) (by omega) (by omega)

def earliest (n c t : ℕ) :=
  room n t ∧ clear (offset c) t ∧ ∀ j, room n j → clear (offset c) j → t≤j

theorem translated (v : 1≤n) (s : c≤n+1) :
    earliest n c t ↔ n+1+c<t+1+c ∧ Nat.Prime (t+1+c) ∧
      ∀ h, n+1+c<h → Nat.Prime h → t+1+c≤h := by
  constructor
  · rintro ⟨u,b,f⟩
    have l := available.mp u
    refine ⟨by omega,(shift l.2 (by omega)).mp b,?_⟩
    intro h e p
    let i := h-c-1
    have g : i+1+c=h := by unfold i;omega
    have z := f i (available.mpr (by omega))
      ((shift (by omega : 2≤i) (by omega : c≤i)).mpr (g.symm ▸ p))
    omega
  rintro ⟨e,g,p⟩
  refine ⟨available.mpr (by omega),(shift (by omega) (by omega)).mpr g,?_⟩
  intro j l t0
  have r := available.mp l
  have z := p (j+1+c) (by omega) ((shift r.2 (by omega)).mp t0)
  omega

end StartDate
