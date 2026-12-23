import RunFamily

noncomputable section
namespace Stripes.Run
open Density Frequency Flow Window.Settling
open scoped Classical

variable {a n p d k b e c h m : ℕ}

theorem observed_index (lo : a < 2^d) (far : c < a) (le : c ≤ b)
    (test : observe b e a d c h m) (rem : k%2^e=b) : symbol k a d=m+1 := by
  obtain ⟨ready,degree⟩ := observed test rem
  have eq := same_symbol lo ready (le.trans (rem ▸ Nat.mod_le _ _))
  rw [degree,show samples c a d=0 by rw [samples,ite_eq_right far.not_ge]] at eq
  have := symbol_eq (k:=k) lo
  omega

theorem Shape.transferred (g : Shape a n p) (lo : a < 2^d)
    (high : symbol b (a+2^d) (d+1)=3) : Seed b a d ∧ Stripes.loss (cleared b) a d=0 := by
  have := g.cap lo b
  have := balance b lo
  exact ⟨⟨lo,by omega,by omega⟩,by omega⟩

def Named (a d b k : ℕ) : Prop :=
  (∀ i, Seed k a i ↔ i=d ∧ k%2^(d-2)=b%2^(d-2)) ∧
  (symbol k (a+2^d) (d+1)=3 ↔ k%2^d=b) ∧
  (∀ i, a < 2^i → Stripes.loss (cleared k) a i =
    if i=d ∧ k%2^(d-2)=b%2^(d-2) ∧ k%2^d≠b then 2 else 0)

/-- One verified example of a transfer identifies both the entrance
    and the exceptional extension for all allowances of its parity. -/
theorem Shape.named (g : Shape a n p) (lo : a < 2^d) (bound : b < 2^d)
    (high : symbol b (a+2^d) (d+1)=3) (same : k%2=b%2) : Named a d b k := by
  obtain ⟨old,free⟩ := g.transferred lo high
  obtain ⟨i,e,z,_,⟨_,_,_,seeds⟩,away,which⟩ :=
    g.classify (Nat.mod_lt b (by decide : 0 < 2))
  obtain ⟨di,bz⟩ := (seeds b d rfl).mp old
  subst i z
  rcases which with full|someCases
  · have := full.2 b rfl
    omega
  · obtain ⟨move,y,small,_,inside⟩ := someCases
    subst e
    have late : 2 ≤ d := by
      have := g.depth_bound lo
      have := g.gap
      have := g.length
      omega
    rw [Nat.sub_add_cancel late] at small inside
    have exception := (inside b rfl).1
    rw [free,Nat.mod_eq_of_lt bound] at exception
    have eq : b=y := by split at exception <;> omega
    subst y
    refine ⟨fun j => seeds _ j same,?_,?_⟩
    · constructor
      · intro now
        have entered := ((seeds _ _ same).mp (g.transferred lo now).1).2
        have result := (inside k entered).2
        split at result <;> omega
      · intro rem
        have reduced : k%2^(d-2)=b%2^(d-2) := by
          rw [← rem,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.sub_le _ _))]
        rw [(inside k reduced).2,ite_eq_left rem]
    · intro j hj
      by_cases exactPlace : j=d ∧ k%2^(d-2)=b%2^(d-2)
      · obtain ⟨rfl,here⟩ := exactPlace
        rw [(inside k here).1]
        split_ifs <;> omega
      · rw [away k j same hj (by omega)]
        split <;> omega

end Stripes.Run
