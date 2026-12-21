import RingJob

/- Read an eligible boundary as the start of a candidate word.
   Rank these words in binary order. A tie gives a set of answers,
   and we will prove when it is legitimate to give only one. -/
namespace Selection
open RingJob Finset
open scoped Fin.NatCast
variable {h : ℕ} [NeZero h]

def code (w : Word h) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*code w n + if w (n : Fin h) then 1 else 0

theorem same_bits {u v : Word h} {m : ℕ} (p : code u m=code v m) :
    ∀ i : ℕ, i<m → u (i:Fin h)=v (i:Fin h) := by
  induction m with
  | zero => exact fun _ g => by omega
  | succ m ih =>
    rw [code,code] at p
    have eq : u (m:Fin h)=v (m:Fin h) := by
      cases x : u (m:Fin h) <;> cases y : v (m:Fin h) <;>
        simp only [x,y,Bool.false_eq_true,ite_false,ite_true] at p <;> first | rfl | omega
    rw [eq] at p
    intro i g
    by_cases e : i=m
    · rwa [e]
    exact ih (by omega) i (by omega)

theorem injective {u v : Word h} (p : code u h=code v h) : u=v := by
  funext i
  have w := same_bits p i.val i.isLt
  rwa [Fin.natCast_eq_mk i.isLt] at w

def value (w : Word h) (i : Fin h) := code (move w i) h

def best (w : Word h) (i : Fin h) : Prop :=
  edge w i ∧ ∀ j, edge w j → value w i ≤ value w j

instance edgeDec (w : Word h) (i : Fin h) : Decidable (edge w i) := by
  unfold edge
  infer_instance

instance bestDec (w : Word h) (i : Fin h) : Decidable (best w i) := by
  unfold best
  infer_instance

def marks (w : Word h) := univ.filter (best w)

theorem member {w : Word h} {i} : i ∈ marks w ↔ best w i := by
  simp [marks]

theorem exists_best {w : Word h} (p : marked w) : (marks w).Nonempty := by
  obtain ⟨i,e⟩ := exists_edge w p
  have g : (univ.filter (edge w)).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨j,m,b⟩ := exists_min_image _ (value w) g
  exact ⟨j,member.mpr ⟨(mem_filter.mp m).2,fun l u => b l
    (mem_filter.mpr ⟨mem_univ _,u⟩)⟩⟩

theorem same_view {w : Word h} {i j} (p : best w i) (q : best w j) :
    move w i=move w j :=
  injective (Nat.le_antisymm (p.2 _ q.1) (q.2 _ p.1))

theorem reroot (w : Word h) (s i : Fin h) :
    best (move w s) i ↔ best w (s+i) := by
  simp only [best,value,shift_edge,composition]
  constructor
  · rintro ⟨e,p⟩
    refine ⟨e,?_⟩
    intro j q
    simpa using p (j-s) (by simpa)
  · exact fun ⟨e,p⟩ => ⟨e,fun j => p (s+j)⟩

/-- A numeric tie-breaker makes this function executable. It is a
    valid physical selector only when the minimum is unique. -/
def pick (w : Word h) : Fin h :=
  if p : (marks w).Nonempty then (marks w).min' p else 0

theorem picked {w : Word h} (p : marked w) : best w (pick w) := by
  rw [pick,dite_eq_left (exists_best p)]
  exact member.mp (min'_mem _ _)

def free (w : Word h) := ∀ s, move w s=w → s=0

theorem no_tie {w : Word h} (p : free w) {i j} (e : move w i=move w j) : i=j := by
  have z := congrArg (fun v => move v (-j)) e
  simp only [composition,add_neg_cancel] at z
  have u : move w (i + -j)=w := z.trans (by funext b;simp [move])
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact p _ u)

theorem consistent {w : Word h} (p : marked w) (g : free w) {s} (l : w s=true) :
    s+pick (move w s) = pick w :=
  no_tie g (same_view ((reroot _ _ _).mp (picked (moved p l))) (picked p))

theorem obstruction {F : Word h → Fin h} (q : correct F)
    {w : Word h} (p : marked w) : free w := by
  intro s e
  have l : w s=true := by
    have x := congrFun e 0
    simpa [move,p.1] using x
  have g := q.2 w p s l
  rw [e] at g
  exact add_right_cancel (g.trans (zero_add (F w)).symm)

theorem selector_iff (h : ℕ) [NeZero h] :
    (∃ F : Word h → Fin h, correct F) ↔ ∀ w : Word h, marked w → free w := by
  constructor
  · rintro ⟨_,g⟩ _ p
    exact obstruction g p
  intro g
  exact ⟨pick,fun _ p => (picked p).1,fun w p _ l => consistent p (g w p) l⟩

end Selection
