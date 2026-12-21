import Planner

/- Interpret the planner's discrete scripts as physical tests. -/
noncomputable section
namespace Execute
open Planner Five ProbeTree Required Branching

def test : Cut → Test
  | .ab => first
  | .bc => fine
  | .cd => middle
  | .de => last

def realize : Plan → ProbeTree.Tree Cell
  | .out c => .leaf c
  | .ask p a b => .ask (test p) (realize a) (realize b)

theorem step {i : Cell} {x : ℝ} (h : region i x) (p : Cut) :
    bit (test p) x = side p i ∧ clear (test p) x := by
  obtain ⟨a,b,c,d⟩ := Menus.all_tests h
  cases p
  · exact a
  · exact b
  · exact c
  · exact d

theorem money (p : Cut) : 1000000 * (test p).fee = fee p := by
  cases p <;> norm_num [fee,test,first,fine,middle,last]

theorem playback {i : Cell} {x : ℝ} (h : region i x) (s : Plan) :
    ok (realize s) x ∧ eval (realize s) x = label s i ∧
    trail (realize s) x = path s i ∧ 1000000 * fees (realize s) x = bill s i := by
  induction s with
  | out a => simp [realize,ok,eval,fees,trail,label,path,bill]
  | ask p l r L R =>
    obtain ⟨a,b⟩ := step h p
    simp only [realize,ok,eval,trail,fees,ProbeTree.next,a,b,label,path,bill,
      true_and,mul_add,money,Nat.cast_add]
    cases side p i <;> simp [L.1,L.2.1,L.2.2.1,L.2.2.2,R.1,R.2.1,R.2.2.1,R.2.2.2]

theorem height_eq (s : Plan) : ProbeTree.depth (realize s) = height s := by
  induction s <;> simp_all [realize,depth,height]

variable {α : Type} [DecidableEq α]
def choose (f : Cell → α) := relabel f (realize (build (shape f)))

theorem works (f : Cell → α) : certified (question f) (choose f) := by
  intro m j x h
  have q := within h
  obtain ⟨k,l,_,r⟩ := playback q (build (shape f))
  have p := Planner.each (shape f) (cell m j)
  have cap : (bill (build (shape f)) (cell m j):ℝ) ≤ 625084 := by exact_mod_cast p.2
  rw [choose,map_ok,map_fees,map_eval,l]
  exact ⟨k,by linarith only [r,cap,bank_floor m],valid_label f p.1⟩

theorem history_eq (f : Cell → α) :
    history (choose f) = path (build (shape f)) := by
  funext i
  rw [history,choose,map_trail]
  exact (playback (sample_region i) _).2.2.1

theorem minimal_trace (f : Cell → α) :
    shape (history (choose f)) = close (shape f) ∧
    ∀ t, certified (question f) t → coarser (shape (history (choose f))) (shape (history t) ) := by
  rw [history_eq,(exact_shape _).1]
  exact ⟨rfl,fun _ h => unavoidable h⟩

theorem rounds_eq (f : Cell → α) :
    depth (choose f) = rounds (shape f) := by
  rw [choose,map_depth,height_eq,(exact_shape _).2.2]

end Execute
