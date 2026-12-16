import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Defs

/-! An independent control for the Porch. A source name denotes an
already resolved arithmetic dependency. Reports and historical use
are separate data. Each test may use any supplier of that test. -/
namespace PrimeWorkshop.Ledger
open Finset

def trials (n : ℕ) : Finset ℕ :=
  (Icc 2 (Nat.sqrt n)).filter Nat.Prime

theorem enough (n : ℕ) (big : 2 ≤ n)
    (checks : ∀ p ∈ trials n, ¬p ∣ n) : Nat.Prime n := by
  refine Nat.prime_def_le_sqrt.mpr ⟨big,?_⟩
  intro m lo hi dv
  have hm : m.minFac.Prime := Nat.minFac_prime (by omega)
  have below := Nat.minFac_le (show 0<m by omega)
  exact checks m.minFac (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm.two_le,below.trans hi⟩,hm⟩)
    ((Nat.minFac_dvd m).trans dv)

variable {I : Type*}

def resilient (req : Finset ℕ) (give : I → ℕ → Prop) :=
  ∀ d ∈ req, ∀ i : I, ∃ j : I, j≠i ∧ give j d

def split (req : Finset ℕ) (give : I → ℕ → Prop) :=
  ∃ group : I → Prop, ∀ d ∈ req,
    (∃ i : I, group i ∧ give i d) ∧ ∃ j : I, ¬ group j ∧ give j d

theorem necessary {req : Finset ℕ} {give : I → ℕ → Prop} (h : split req give) :
    resilient req give := by
  obtain ⟨team,both⟩ := h
  intro d hd i
  obtain ⟨⟨u,hu,gu⟩,⟨v,hv,gv⟩⟩ := both d hd
  by_cases e : u=i
  · exact ⟨v,fun t ↦ hv ((e.trans t.symm) ▸ hu),gv⟩
  · exact ⟨u,e,gu⟩

/-- With at most two required checks we can use either a common
supplier and the rest, or one source from each of two disjoint pools. -/
theorem two_checks [Nonempty I] {req : Finset ℕ} {give : I → ℕ → Prop}
    (subset : req ⊆ {2,3}) (h : resilient req give) : split req give := by
  classical
  obtain ⟨start⟩ := ‹Nonempty I›
  by_cases one : ∃ u, ∀ d ∈ req, give u d
  · obtain ⟨u,hits⟩ := one
    refine ⟨fun j ↦ j=u, fun d hd ↦ ⟨⟨u,rfl,hits d hd⟩,h d hd u⟩⟩
  have h₂ : 2 ∈ req := by
    by_contra no
    apply one
    by_cases three : 3 ∈ req
    · obtain ⟨u,_,hit⟩ := h 3 three start
      exact ⟨u,fun d hd ↦ by have := subset hd; simp at this; grind⟩
    · exact ⟨start,fun d hd ↦ by have := subset hd; simp at this; grind⟩
  have h₃ : 3 ∈ req := by
    by_contra no
    obtain ⟨u,_,hit⟩ := h 2 h₂ start
    exact one ⟨u,fun d hd ↦ by have := subset hd; simp at this; grind⟩
  have disjoint (i : I) (a : give i 2) (b : give i 3) : False := by
    apply one
    exact ⟨i,fun d hd ↦ by have := subset hd; simp at this; grind⟩
  obtain ⟨u,_,hu⟩ := h 2 h₂ start
  obtain ⟨v,_,hv⟩ := h 3 h₃ start
  obtain ⟨x,xu,hx⟩ := h 2 h₂ u
  obtain ⟨y,yv,hy⟩ := h 3 h₃ v
  refine ⟨fun i ↦ i=u ∨ i=v,?_⟩
  intro d hd
  rcases (show d=2 ∨ d=3 by simpa using subset hd) with rfl|rfl
  · exact ⟨⟨u,.inl rfl,hu⟩,x,fun he ↦ he.elim xu (fun e ↦ disjoint x hx (e.symm ▸ hv)),hx⟩
  · exact ⟨⟨v,.inr rfl,hv⟩,y,fun he ↦ he.elim (fun e ↦ disjoint y (e.symm ▸ hu) hy) yv,hy⟩

theorem before_29 [Nonempty I] {p : ℕ} (pr : p.Prime) (small : p<29)
    (give : I → ℕ → Prop) : resilient (trials p) give ↔ split (trials p) give := by
  have sub : trials p ⊆ {2,3} := by
    have h : ∀ n : Fin 29, (n:ℕ).Prime → ∀ j ∈ trials n, j∈({2,3}:Finset ℕ) := by
      decide +kernel
    exact fun {j} hj ↦ h ⟨p,small⟩ pr j hj
  exact ⟨two_checks sub,necessary⟩

/-- A supplies 2 and 3. B supplies 2 and 5. C supplies 3 and 5. -/
def supplies (i : Fin 3) (d : ℕ) :=
  d ∈ (![({2,3}:Finset ℕ),{2,5},{3,5}] i)

theorem small_lists : trials 17 = {2,3} ∧ trials 29 = {2,3,5} := by decide +kernel

theorem robust : resilient (trials 29) supplies := by
  unfold resilient supplies
  decide +kernel

theorem no_two : ¬ split (trials 29) supplies := by
  classical
  rintro ⟨team,h⟩
  let color := fun i ↦ decide (team i)
  have impossible : ¬ ∃ paint : Fin 3 → Bool, ∀ d ∈ trials 29,
      (∃ i, paint i = true ∧ supplies i d) ∧ (∃ j, paint j = false ∧ supplies j d) := by
    unfold supplies
    decide +kernel
  exact impossible ⟨color,by simpa [color] using h⟩

#print axioms enough
#print axioms before_29
#print axioms robust
#print axioms no_two
end PrimeWorkshop.Ledger
