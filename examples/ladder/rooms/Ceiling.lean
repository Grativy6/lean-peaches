import Merges

/-! The two smallest ways to pool residues have four labels. On
allowing a fourth deletion even the entire seven-bin view can fail. -/
namespace SevenCounters
open Seven Finset LostDigits BinarySlices.Ticket CleanPeaches.CorpusReceipt

def folded (x : Letter) : Fin 4 := ![0,1,0,2,3,3,2] x
def parallel (x : Letter) : Fin 4 := ![0,1,0,2,2,3,3] x

theorem both : SevenCounters.preserves folded ∧ SevenCounters.preserves parallel := by
  constructor
  · apply safe
    left
    unfold refines
    decide +kernel
  apply safe
  right
  unfold refines
  decide +kernel

theorem only_shapes {T : Type} [Fintype T] [DecidableEq T] (f : Letter → T) :
    SevenCounters.preserves f ↔ refines f folded ∨ refines f parallel := by
  have a : ∀ x y, folded x = folded y ↔ palette longTable x = palette longTable y := by
    decide +kernel
  have b : ∀ x y, parallel x = parallel y ↔ palette alt x = palette alt y := by
    decide +kernel
  rw [pools_iff]
  simp only [refines,a,b]

theorem hist_transfer {s t : Finset ℕ} (eq : hist 7 s = hist 7 t) :
    bins id s = bins id t := by
  funext z
  have h := congrFun eq z.val
  simpa only [bins,id_eq,Fin.ext_iff,letter,hist] using h

theorem end_point (k : ℕ) {T : Type} (post : (ℕ → ℕ) → T) :
    let m := 2^(6*k+4)
    ∃ s t, stretch 4 (row m 1) s ∧ stretch 4 (row m 2) t ∧
      s.card = t.card ∧ post (hist 7 s) = post (hist 7 t) ∧
      (∀ w q, residue w q s = residue w q t) ∧
      view (6*k+4) 1 = view (6*k+4) 2 := by
  obtain ⟨big,per⟩ := standard k
  obtain ⟨a,b⟩ := cut_four big (le_refl 4)
  have eq := match_four big per
  have binsEq := hist_transfer eq
  refine ⟨_,_,a,b,same_size binsEq,congrArg post eq,?_,blind k 1 2⟩
  intro w q
  have h := transfer_bins binsEq (palette w) (fun x y e => congrArg (palette w) e)
  unfold residue signed
  rw [same_size binsEq]
  exact congrArg (fun u : ℕ => ((u:ℤ)-4*↑(row (2^(6*k+4)) 2 \ Icc 0 3).card) % (q:ℤ)) h

def otherB : Case 0 := trial 1 4 5 (by decide +kernel)
def wholeA : Case 0 := trial 0 66 66 (by decide +kernel)

theorem shift_cost :
    counter wholeA ≠ counter otherB ∧
    ((report (plain 26) wholeA.val.2 + wholeA.val.2.card) % 26 =
     (report (plain 26) otherB.val.2 + otherB.val.2.card) % 26) ∧
    countLost wholeA ≠ countLost otherB := by decide +kernel

#print axioms only_shapes
#print axioms end_point
end SevenCounters
