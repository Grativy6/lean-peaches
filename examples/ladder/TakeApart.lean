import EndOptimum

/-! Assemble every supported eight-question piece from the extra
addresses, retaining repetitions. A remaining clean part is read
from the six landmark counts. -/
namespace Ladder
open Mixed ExactCut MissingReply

variable {m g i j k l h : ℕ} {xs ys : List ℕ}

def spareList (m : ℕ) (xs : List ℕ) := xs.filter (fun x => decide
  ((2 ≤ x ∧ x < m) ∨ (m+2 ≤ x ∧ x < 2*m) ∨
   (2*m+2 ≤ x ∧ x < 3*m) ∨ (3*m+2 ≤ x ∧ x < 4*m)))

theorem listed {x : ℕ} : x ∈ spareList m xs ↔ x ∈ xs ∧ extra m x := by
  simp only [spareList,List.mem_filter,decide_eq_true_eq,extra,low,high,or_assoc]

theorem count_spare {x : ℕ} (hx : extra m x) (xs : List ℕ) :
    (spareList m xs).count x = xs.count x := by
  apply List.count_filter
  simp only [decide_eq_true_eq]
  simpa only [extra,low,high,or_assoc] using hx

theorem matching {p : ℕ → Prop} (takes : ∀ x, p x → extra m x) (ys : List ℕ) :
    charge p (spareList m ys) = charge p ys := by
  classical
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    by_cases t : extra m x
    · have eq : spareList m (x::ys) = x :: spareList m ys := by
        simp only [spareList,List.filter_cons,decide_eq_true_eq]
        rw [ite_eq_left (by simpa only [extra,low,high,or_assoc] using t)]
      rw [eq,charge,charge,ih]
    have eq : spareList m (x::ys) = spareList m ys := by
      simp only [spareList,List.filter_cons,decide_eq_true_eq]
      rw [ite_eq_right (by simpa only [extra,low,high,or_assoc] using t)]
    rw [eq,charge,ih,ite_eq_right (mt (takes x) t),Nat.add_zero]

def blocks (m : ℕ) (zs : List ℕ) := zs.flatMap (eight m)
def pieces (m i j k : ℕ) (zs : List ℕ) := clean m i j k ++ blocks m zs

theorem block_shape (hm : 4 ≤ m) (ok : ∀ x ∈ xs, extra m x) :
    Shape m 0 0 0 (charge (low m) xs) (charge (high m) xs) (blocks m xs) := by
  classical
  have size : 3 ≤ m := by omega
  induction xs with
  | nil => exact nil_shape _
  | cons x xs ih =>
    have tail := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    have t := ok x List.mem_cons_self
    rw [show blocks m (x::xs) = eight m x ++ blocks m xs by rfl,charge,charge]
    rcases t with p|p
    · have no : ¬high m x := by unfold low at p; unfold high;omega
      rw [ite_eq_left p,ite_eq_right no,Nat.add_zero,Nat.add_comm _ 1]
      simpa only [Nat.zero_add,Nat.add_zero] using (eight_low size p).plus tail
    have no : ¬low m x := by unfold high at p;unfold low;omega
    rw [ite_eq_right no,ite_eq_left p,Nat.add_zero,Nat.add_comm _ 1]
    simpa only [Nat.zero_add] using (eight_high size p).plus tail

theorem picked (hm : 4 ≤ m) (ok : ∀ x ∈ ys, extra m x) (i j k : ℕ) :
    Shape m i j k (charge (low m) ys) (charge (high m) ys) (pieces m i j k ys) := by
  simpa only [Nat.zero_add,Nat.add_zero,pieces] using
    (clean_shape (by omega : 3 ≤ m) i j k).plus (block_shape hm ok)

theorem takeaway (x : ℕ) (hx : ¬core m x) (i j k : ℕ) (ys : List ℕ) :
    (pieces m i j k ys).count x = ys.count x := by
  have off : (clean m i j k).count x = 0 :=
    List.count_eq_zero.mpr fun h => hx (in_clean h)
  have one (y : ℕ) : (eight m y).count x = [y].count x := by
    unfold core at hx
    unfold eight
    split <;> simp (disch := omega)
  rw [pieces,List.count_append,off,Nat.zero_add]
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change (eight m y ++ blocks m ys).count x = ([y] ++ ys).count x
    rw [List.count_append,List.count_append,one,ih]

theorem assemble (hm : 4 ≤ m) (r : Rule m g xs) :
    ∃ i j k ys, (∀ x ∈ ys, extra m x) ∧ i+j+k+2*ys.length = g ∧ xs.Perm (pieces m i j k ys) := by
  let zs := spareList m xs
  have good : ∀ x ∈ zs, extra m x := fun _ hx => (listed.mp hx).2
  have len : zs.length = charge (low m) xs + charge (high m) xs := by
    rw [←all_count (extra m) zs good,matching (fun _ a => a),extra_count]
  obtain ⟨i,j,k,eq,a⟩ := r.weights
  refine ⟨i,j,k,zs,good,by rw [len,eq],?_⟩
  have b := picked hm good i j k
  unfold zs at b
  rw [matching (m:=m) (p:=low m) (fun _ h => Or.inl h),
    matching (m:=m) (p:=high m) (fun _ h => Or.inr h)] at b
  have sz := a.size.trans b.size.symm
  have sub : (pieces m i j k zs).Subperm xs := by
    rw [List.subperm_ext_iff]
    intro x hx
    by_cases t : core m x
    · exact (b.overlap a _ t).le
    have z := List.count_pos_iff.mpr hx
    rw [takeaway x t] at z ⊢
    have h := good x (List.count_pos_iff.mp z)
    exact (count_spare h xs).le
  exact (sub.perm_of_length_le sz.le).symm
end Ladder
