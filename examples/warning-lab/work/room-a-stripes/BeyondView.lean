import BudgetWords
import Unbounded

noncomputable section
namespace Stripes.Moments
open Density Window.Settling Window.Roots Phase

/-- The comparison uses relative index and lost degree, not raw
    polynomial degree, which includes the varying sample counts. -/
def SameView (k l D : ℕ) : Prop :=
  (∀ d ≤ D, ∀ a < 2^d, symbol k a d=symbol l a d) ∧
  (∀ d < D, ∀ a < 2^d, loss (cleared k) a d=loss (cleared l) a d) ∧
  lost (cleared k) 0 0 D=lost (cleared l) 0 0 D

theorem common_view {k l D e : ℕ} (fit : tri D ≤ e) (same : k%2^e=l%2^e) :
    SameView k l D := by
  refine ⟨?_,?_,?_⟩
  · intro d le a lo
    have low := (tri_mono le).trans fit
    exact (uniform_index lo low same).trans (uniform_index lo low rfl).symm
  · intro d lt a lo
    have low := (tri_mono (show d+1 ≤ D from lt)).trans fit
    exact (uniform_split lo low same).trans (uniform_split lo low rfl).symm
  have first := window k (d:=0) (n:=D) (a:=0) (by decide) (by simpa : tri (0+D) ≤ e)
  have second := window l (d:=0) (n:=D) (a:=0) (by decide) (by simpa : tri (0+D) ≤ e)
  rw [same] at first
  exact first.trans second.symm

/-- Agreement out to any chosen depth can coexist with an
    arbitrarily larger eventual deficit on a whole longer ending. -/
theorem beyond_view (k D h e : ℕ) :
    ∃ p b : ℕ, max e (tri D) ≤ p ∧ b < 2^p ∧
      ∀ l : ℕ, l%2^p=b →
        l%2^e=k%2^e ∧ SameView l k D ∧
        k-(places k).card+2*h ≤ l-(places l).card := by
  let r := max e (tri D)
  obtain ⟨p,b,grow,word,keep⟩ := unbounded_in_class (k+h) r (k%2^r) (Nat.mod_lt _ (Nat.two_pow_pos _))
  refine ⟨p,b,grow,word,?_⟩
  intro l rem
  obtain ⟨same,cost⟩ := keep l rem
  have modEq := congrArg (· % 2^e) same
  have le : e ≤ r := le_max_left _ _
  rw [Nat.mod_mod_of_dvd l (pow_dvd_pow _ le),Nat.mod_mod_of_dvd k (pow_dvd_pow _ le)] at modEq
  exact ⟨modEq,common_view (le_max_right _ _) same,by omega⟩

/-- Even the whole verified horizon of one allowance cannot be
    transferred as an exact total from a finite observation alone. -/
theorem beyond_horizon (k h e : ℕ) :
    ∃ p b : ℕ, max e (tri (horizon k)) ≤ p ∧ b < 2^p ∧
      ∀ l : ℕ, l%2^p=b → l%2^e=k%2^e ∧ SameView l k (horizon k) ∧
        (places k).card+lost (cleared l) 0 0 (horizon k)=k ∧
        lost (cleared l) 0 0 (horizon k)+2*h ≤ l-(places l).card := by
  obtain ⟨p,b,grow,word,keep⟩ := beyond_view k (horizon k) h e
  refine ⟨p,b,grow,word,?_⟩
  intro l rem
  obtain ⟨same,view,cost⟩ := keep l rem
  have eq := total_loss k
  have := view.2.2
  exact ⟨same,view,by omega,by omega⟩

theorem at_own_horizon (k : ℕ) :
    let D := horizon k
    let e := tri D
    (places k).card + lost (segment (k%2^e) e) 0 0 D=k := by
  dsimp only
  rw [← finite_input,total_loss]

end Stripes.Moments
