import QuietArc

/- Select the least binary view among affordable boundaries. Its
   offset from every permissible terminal mark fits the same code. -/
namespace ShortCode
open Finset RingJob Selection Slice QuietArc
open scoped Fin.NatCast
variable {h f m : ℕ} [NeZero h]

def minima (w : Word h) (m : ℕ) : Finset (Fin h) :=
  univ.filter fun i =>
    candidate w m i ∧ ∀ j, candidate w m j → value w i ≤ value w j

def choose (m : ℕ) (w : Word h) : Fin h :=
  if e : (minima w m).Nonempty then (minima w m).min' e else 0

theorem minimizer {w : Word h} (r : domain f w) (p : 0<f) (l : f<h) :
    let i := choose (cost h f) w
    candidate w (cost h f) i ∧
      ∀ j, candidate w (cost h f) j → value w i ≤ value w j := by
  let k := cost h f
  obtain ⟨i,g⟩ := finds r p l
  obtain ⟨z,u,v⟩ := exists_min_image (univ.filter (candidate w k)) (value w)
    ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  have ne : (minima w k).Nonempty :=
    ⟨z,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2,fun j q =>
      v j (mem_filter.mpr ⟨mem_univ _,q⟩)⟩⟩
  dsimp only
  rw [choose,dite_eq_left ne]
  exact (mem_filter.mp (min'_mem _ ne)).2

theorem wins (p : 0<f) (l : f<h)
    (rigid : ∀ w : Word h, domain f w → free w) :
    rule f (choose (h:=h) (cost h f)) := by
  refine ⟨fun w r => valid (minimizer r p l).1 (arithmetic p l).2.1 (by omega),?_⟩
  intro w r s v
  let i := choose (cost h f) w
  let j := choose (cost h f) (move w s)
  have a := minimizer r p l
  have b := minimizer (moved_domain r v) p l
  have lo : value w i ≤ value w (s+j) := a.2 _ ((shifts w s j _).mp b.1)
  have ok : candidate (move w s) (cost h f) (i-s) :=
    (shifts w s _ _).mpr (by rw [add_sub_cancel];exact a.1)
  have hi := b.2 (i-s) ok
  rw [value,value,composition,composition,add_sub_cancel] at hi
  exact no_tie (rigid w r) (Selection.injective (Nat.le_antisymm hi lo))

theorem bound (p : 0<f) (l : f<h) {w : Word h} (r : domain f w) :
    (choose (cost h f) w).val < cost h f := by
  have z := (minimizer r p l).1.2 0 r.1.1
  rwa [sub_zero] at z

theorem upper (p : 0<f) (l : f<h)
    (rigid : ∀ w : Word h, domain f w → free w) (large : cost h f ≤ m) :
    fits h f m := by
  let F := choose (h:=h) (cost h f)
  let send := fun w : Word h =>
    if e : (F w).val < m then (⟨(F w).val,e⟩ : Fin m) else
      ⟨0,Nat.le_trans (arithmetic p l).1 large⟩
  let read := fun x : Fin m => (x.val : Fin h)
  have e : ∀ w, domain f w → read (send w) = F w := by
    intro w d
    have u := Nat.lt_of_lt_of_le (bound p l d) large
    unfold read send
    rw [dite_eq_left u,Fin.natCast_eq_mk (F w).isLt]
  have good : rule f F := wins p l rigid
  refine ⟨send,read,?_,?_⟩
  · intro w d
    dsimp only
    rw [e _ d]
    exact good.1 w d
  intro w d s a
  dsimp only
  rw [e _ (moved_domain d a),e _ d]
  exact good.2 w d s a

theorem exact_price (p : 0<f) (l : f<h) :
    fits h f m ↔ (∀ w : Word h, domain f w → free w) ∧ cost h f ≤ m := by
  constructor
  · intro e
    have minimum := Slice.lower e p l
    obtain ⟨_,_,ok⟩ := e
    refine ⟨?_,minimum⟩
    intro w d s same
    have u := congrFun same 0
    have lit : w s=true := by simpa [move,d.1.1] using u
    have g := ok.2 w d s lit
    rw [same] at g
    exact add_right_cancel (g.trans (zero_add _).symm)
  exact fun ⟨r,u⟩ => upper p l r u

theorem at_nineteen (p : 0<f) (l : f<19) (m : ℕ) :
    fits 19 f m ↔ 19-18/f ≤ m := by
  rw [exact_price p l]
  exact and_iff_right (fun _ d => obstruction First.reader19 d.1)

end ShortCode
