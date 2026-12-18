import Split

/- Use the same seven masks as the earlier shared-center construction.
   A and G each acquire two distinct slots, commanded together. -/
namespace Nine
noncomputable section
open Seven
local notation "φ" => Real.goldenRatio
abbrev P := ℝ × ℝ × ℝ
def evalV (v : Vec) : P := (val v.x/3,val v.y/3,val v.z/3)
def size (p : P) := p.1^2 + p.2.1^2 + p.2.2^2
def target := φ + 2

def liftX (v : Vec) := Real.sqrt (target - size (evalV v)/4)
def plus (v : Vec) : P := (liftX v,val v.y/6,val v.z/6)
def minus (v : Vec) : P := (-liftX v,val v.y/6,val v.z/6)

theorem preserve (v : Vec) (hx : v.x = O) : plus v + minus v = evalV v := by
  ext <;> simp [plus,minus,evalV,hx,O,val] <;> ring

theorem equal (v : Vec) (hx : v.x = O) (ok : size (evalV v) ≤ 4*target) :
    size (plus v) = target ∧ size (minus v) = target := by
  have r : liftX v ^ 2 = target - size (evalV v)/4 :=
    Real.sq_sqrt (by linarith)
  have z : val v.x = 0 := by simp [hx,O,val]
  simp only [size,plus,minus,neg_sq,r,evalV,z]
  constructor <;> ring

theorem roomA : size (evalV A) ≤ 4*target := by
  have h : val (T.sub X) / 3 = φ-1 := by
    rw [C.sub,value_add,value_neg]
    norm_num [val,T,X];ring
  have coord : val ((T.sub X).add L)/3 = (φ-1) + val L/3 := by
    rw [value_add];linarith
  change (val O / 3)^2 + (val K / 3)^2 + (val ((T.sub X).add L) / 3)^2 ≤ _
  rw [coord,show val O = 0 by simp [val,O]]
  unfold target
  linarith [realizes_sqrt.1, Real.goldenRatio_sq,Real.goldenRatio_pos,
    sq_nonneg (φ-1-val L/3),sq_nonneg (val K/3)]

theorem roomG : size (evalV G) ≤ 4*target := by
  have h (a : C) : val (X.sub a)/3 = 1-val a/3 := by
    rw [C.sub,value_add,value_neg,show val X = 3 by norm_num [val,X]];ring
  change (val O / 3)^2 + (val (X.sub K)/3)^2 + (val (X.sub L)/3)^2 ≤ _
  rw [h,h,show val O = 0 by simp [val,O]]
  unfold target
  linarith [realizes_sqrt.1, Real.goldenRatio_pos,
    sq_nonneg (1+val K/3),sq_nonneg (1+val L/3)]

/-- Two output slots with one tag are distinct chairs selected together. -/
def resolve (v : Vec) (i : Nat) : List (P × Nat) :=
  if v = A ∨ v = G then [(plus v,i),(minus v,i)] else [(evalV v,i)]

def expand (xs : List (Vec × Nat)) := xs.flatMap (fun (v,i) => resolve v i)
def bench := expand arrows.zipIdx

theorem count : bench.length = 9 := by rfl

theorem fixed : ∀ a ∈ bench, size a.1 = target := by
  have ha := equal A rfl roomA
  have hg := equal G rfl roomG
  have list : bench = [(plus A,0),(minus A,0),(evalV ⟨O,X,T.neg⟩,1),
    (evalV ⟨T,O,X⟩,2),(evalV ⟨T.neg,O,X⟩,3),(evalV ⟨X,T,O⟩,4),
    (evalV ⟨X,T.neg,O⟩,5),(plus G,6),(minus G,6)] := rfl
  rw [list]
  intro a h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ha.1
  · exact ha.2
  rotate_left 5
  · exact hg.1
  · exact hg.2
  all_goals
    norm_num [size,evalV,target,val,T,X,O,C.neg]
    linarith [Real.goldenRatio_sq]

def takeV (s : Nat) (p : Vec) (e : Vec × Nat) :=
  if s.testBit e.2 then Seven.add p e.1 else p
def takeP (s : Nat) (p : P) (e : P × Nat) :=
  if s.testBit e.2 then p + e.1 else p

theorem linear (p v : Vec) : evalV (Seven.add p v) = evalV p + evalV v := by
  ext <;> simp [evalV,Seven.add,value_add] <;> ring

theorem fold (xs : List (Vec × Nat)) (p : Vec) (s : Nat) :
    (expand xs).foldl (takeP s) (evalV p) = evalV (xs.foldl (takeV s) p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨v,i⟩ := e
    rw [show expand ((v,i)::xs) = resolve v i ++ expand xs from rfl,
        List.foldl_append,List.foldl_cons,← ih]
    congr 1
    by_cases h : v = A ∨ v = G
    · have hx : v.x = O := by rcases h with rfl | rfl <;> rfl
      rw [resolve,ite_eq_left h]
      cases y : s.testBit i <;> simp [takeV,takeP,y,linear,add_assoc,preserve v hx]
    · rw [resolve,ite_eq_right h]
      cases y : s.testBit i <;> simp [takeV,takeP,y,linear]

theorem every_vertex (s : Nat) :
    bench.foldl (takeP s) (evalV (Seven.neg center)) = evalV (point s) :=
  fold arrows.zipIdx (Seven.neg center) s

theorem one_center : evalV (Seven.neg center) = (-(1:ℝ),-(1:ℝ),-(1:ℝ)) := by
  norm_num [evalV,Seven.neg,center,C.neg,X,val]

end
end Nine
