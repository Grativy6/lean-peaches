import Rotate10
namespace Window.Digit
open Finset Seven BinarySlices.Ticket

def nearPair : Weights
  | 2 | 3 | 7 => 1
  | 4 | 5 => 3
  | 8 | 9 => 10
  | _ => 0
def three : Weights
  | 2 => 1
  | 3 | 4 | 5 => 15
  | 6 | 7 => 4
  | 8 | 9 => 18
  | _ => 0

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem shared_rate (x : ℕ) : sharp x x x x 20 := by
  constructor
  · have g (h : ℕ) (p : phase h) : passes 20 price h := safe_twenty h p
    exact ⟨fixed,fun _ _ => rfl,g 2 (by unfold phase;decide),g 4 (by unfold phase;decide),
      g 8 (by unfold phase;decide),g 6 (by unfold phase;decide)⟩
  · rintro q p ⟨f,_,a,b,c,d⟩
    refine minimal p (f x) ((reduction _ _).mpr ?_)
    intro h z
    rcases z with rfl|rfl|rfl|rfl <;> assumption

theorem isolated_rate (x y : ℕ) (ne : x≠y) : sharp x x x y 19 := by
  constructor
  · let g : Maker := fun i => if i=x then three else permute three
    refine ⟨g,?_,?_,?_,?_,?_⟩
    · intro _ i; unfold g; split <;> rfl
    all_goals
      simp only [g,ite_true,ite_eq_right ne.symm]
      apply run_small
      unfold small_test
      decide +kernel
  · rintro q p ⟨g,_,a,b,c,_⟩
    by_contra! bad
    obtain ⟨f,m,e,l,u⟩ := normalize p (by omega) a
    have proof : attempt q (f 2)=true := detected_on (m _ a) (m _ b) (m _ c)
      (fun h => (not_le.mpr bad h).elim) e u
    have r : passed q=true := List.any_eq_true.mpr ⟨_,l,proof⟩
    exact Bool.noConfusion ((none_small (by omega : q<20)).symm.trans r)

theorem opposite_rate (x y : ℕ) (ne : x≠y) : sharp x y x y 15 := by
  constructor
  · let g : Maker := fun i => if i=x then informed 1 else informed 0
    refine ⟨g,?_,?_,?_,?_,?_⟩
    · intro _ i; unfold g;split <;> rfl
    all_goals
      simp only [g,ite_true,ite_eq_right ne.symm]
      apply run_small
      unfold small_test
      decide +kernel
  · rintro q p ⟨g,_,a,_,b,_⟩
    by_contra! bad
    obtain ⟨f,m,e,l,u⟩ := normalize p (by omega) a
    exact excludes no_pair bad l (double_visible (m _ a) (m _ b) e u)

theorem adjacent_rate (x y : ℕ) (ne : x≠y) : sharp x x y y 12 := by
  constructor
  · let g : Maker := fun i => if i=x then nearPair else permute (permute nearPair)
    refine ⟨g,?_,?_,?_,?_,?_⟩
    · intro _ i; unfold g;split <;> rfl
    all_goals
      simp only [g,ite_true,ite_eq_right ne.symm]
      apply run_small
      unfold small_test
      decide +kernel
  · rintro q p ⟨g,_,a,_⟩
    by_contra! bad
    obtain ⟨f,m,e,l,u⟩ := normalize p (by omega) a
    exact excludes no_one bad l (first_visible (m _ a) e u)

end Window.Digit
