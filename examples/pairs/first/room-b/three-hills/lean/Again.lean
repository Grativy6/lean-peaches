import ThreeHills

/- Two derivations. The second obtains the explicit inputs of the
   cross-language argument from the unbounded algebraic constructions. -/
namespace Orchard
open Window.Warning ThreeHills
set_option exponentiation.threshold 8192

theorem supplied :
    hypothesis 10 96 15 1 ∧ hypothesis 12 415 20 1 ∧ hypothesis 14 4098 23 2 :=
  ⟨Heights.ten,Heights.twelve,Heights.fourteen⟩

theorem original (n : ℕ) :
    (Extra n 10 ↔ n=21) ∧ (Extra n 12 ↔ n=25) ∧ (Extra n 14 ↔ n=29) :=
  ⟨ten_iff n,twelve_iff n,fourteen_iff n⟩

theorem again (n : ℕ) :
    (Extra n 10 ↔ n=21) ∧ (Extra n 12 ↔ n=25) ∧ (Extra n 14 ↔ n=29) :=
  ⟨ten_law supplied.1 n,twelve_law supplied.2.1 n,fourteen_law supplied.2.2 n⟩

theorem first_width (q : ℕ) : OneLess.Retains q ↔ 23≤q := OneLess.sharp q

end Orchard
