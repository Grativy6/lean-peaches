import Countertree

/- The displayed table is unchanged forever. Keep every actual
   history through the reset. Allow just the first fork to differ
   in addition to redistributing the second. An entire count can
   then lose all its pairs. -/
noncomputable section
namespace Unfixed
open GapWord Pattern Flow Hidden Earned Tilt ThreePast Countertree Totals Together
variable {w : Rates} {D : ℕ}

theorem list : Masks.byCount 3 2={A,B,C} := by decide

theorem arms (a : optimal w 0 3 D) :
    let x := fun p => D*hc (exampleTree w) p
    let y := fun p => D*ch (exampleTree w) p
    (x A,y A,x B,y B,x C,y C)=(1,0,0,3,2,0) := by
  have unit (p : Word) (l : p.length=3) :
      D*hc (exampleTree w) p=scale (true::false::p) ∧
      D*ch (exampleTree w) p=scale (false::true::p) := by
    constructor
    · unfold hc exampleTree
      rw [mul_left_comm,weight,GapWord.last,List.length_cons,List.length_cons,l,
        Together.paid a,mul_one]
    unfold ch exampleTree
    rw [mul_left_comm,Packets.child a (N:=3) (by simp [l]) (by simp [GapWord.last]),mul_one]
  dsimp only
  rw [(unit A rfl).1,(unit A rfl).2,(unit B rfl).1,(unit B rfl).2,(unit C rfl).1,(unit C rfl).2]
  norm_num [scale,bias,sign,spike,A,B,C]

theorem missed (a : optimal w 0 3 D) : ¬seen (exampleTree w) 3 2 := by
  rintro ⟨p,l,f,h⟩
  obtain ⟨x,y⟩ := (on_both a (valid a) _ l).mp h
  have u := mul_pos (Packets.price a) x
  have v := mul_pos (Packets.price a) y
  have g := (Masks.by_count _ _ _).mpr ⟨l,f⟩
  rw [list] at g
  simp only [Finset.mem_insert,Finset.mem_singleton] at g
  have z := arms a
  simp only [Prod.mk.injEq] at z
  rcases g with rfl|rfl|rfl <;> linarith

theorem example_at_reset (a : optimal w 0 3 D) :
    ∃ μ, Shows μ w ∧ (∀ n, Hidden.counted μ n D) ∧
      (∀ p : Word, p.length≤3 → μ p=weight w p) ∧ ¬seen μ 3 2 := by
  refine ⟨exampleTree w,valid a,whole a,fun p l => ?_,missed a⟩
  rw [exampleTree,initial p l,one_mul]

end Unfixed
