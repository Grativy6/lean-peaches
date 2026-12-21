import Buckets

/- Index a single-hold parent by the number i of earlier changes.
   The displayed group at length l has exactly the indices 0..l-2. -/
noncomputable section
namespace OneHold
open Finset GapWord Masks
variable {l i j : ℕ}

def path (l i : ℕ) : Word :=
  List.replicate (l-(i+1)) true ++ false::List.replicate i true

theorem size (t : i<l) : (path l i).length=l := by
  simp [path];omega

theorem tail (t : i<l) : path (l+1) i=true::path l i := by
  rw [path,path,show l+1-(i+1)=l-(i+1)+1 by omega,
    List.replicate_succ,List.cons_append]

theorem last_hold (i) : path (i+1) i=false::List.replicate i true := by
  simp [path]

theorem index (l i) : (path l i).idxOf false=l-(i+1) := by
  rw [path,List.idxOf_append_of_notMem (by simp),List.length_replicate]
  simp

theorem inject (a : i<l) (b : j<l) (e : path l i=path l j) : i=j := by
  have g := congrArg (List.idxOf false) e
  rw [index,index] at g
  omega

theorem activity (t : i<l) : changes (path l i)=l-1 := by
  rw [path,Loss.common_count,TwoPaths.all_changes,changes,TwoPaths.all_changes]
  omega

theorem date (t : i<l-1) : last (path l i)=l := by
  cases l with
  | zero => omega
  | succ l => rw [tail (by omega),last,size (by omega)]

theorem member (t : i<l-1) : path l i ∈ fibre l l (l-1) :=
  (Masks.member _ _ _ _).mpr ⟨size (by omega),date t,activity (by omega)⟩

theorem iff_cell {t r f} (e : i<l-1) :
    path l i ∈ fibre t r f ↔ l=t ∧ l=r ∧ l-1=f := by
  rw [Masks.member,size (by omega),date e,activity (by omega)]

theorem all (N : ℕ) :
    (range (N+2)).image (path (N+3))=ThinCell.group N := by
  have into : (range (N+2)).image (path (N+3)) ⊆ ThinCell.group N := by
    apply image_subset_iff.mpr
    intro i t
    exact member (l:=N+3) (mem_range.mp t)
  apply eq_of_subset_of_card_le into
  have a : Set.InjOn (path (N+3)) ↑(range (N+2)) :=
    fun _ i _ j eq => inject (Nat.lt_succ_of_lt (mem_range.mp i))
      (Nat.lt_succ_of_lt (mem_range.mp j)) eq
  rw [card_image_iff.mpr a,card_range,ThinCell.size]

end OneHold
