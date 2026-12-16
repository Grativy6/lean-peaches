import Alternating

namespace Ladder
open ExactCut Mixed MissingReply

variable {m n : ℕ}

theorem all_count (p : ℕ → Prop) (ys : List ℕ) (h : ∀ x ∈ ys, p x) :
    charge p ys = ys.length := by
  classical
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    have y := h x List.mem_cons_self
    rw [charge,ite_eq_left y,ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),List.length_cons]

theorem size_pattern (hm : 4 ≤ m) (even : m=2*n+2) :
    (pattern m n).length = 4*(2*m-5) := by
  simp only [pattern,side,heavy,List.length_append,List.length_replicate,strip_length]
  omega

theorem full_pattern (hm : 4 ≤ m) (even : m=2*n+2) :
    Tight m (2*m-5) (pattern m n) ∧ charge (low m) (pattern m n) = n ∧
    charge (high m) (pattern m n) = n := by
  have size : 3 ≤ m := by omega
  have l : charge (low m) (strip (m+2) n) = n := by
    rw [all_count,strip_length]
    intro x hx
    obtain ⟨j,lt,e⟩ := (in_strip ..).mp hx
    unfold low;omega
  have h : charge (high m) (strip (2*m+3) n) = n := by
    rw [all_count,strip_length]
    intro x hx
    obtain ⟨j,lt,e⟩ := (in_strip ..).mp hx
    unfold high;omega
  have t := total size (pattern m n)
  obtain ⟨p,q,s,u⟩ := unpack size (pattern m n)
  have cap := bound (used m) (pattern m n)
  obtain ⟨a,b,c,d,w,z⟩ := heavy_counts hm even
  have sum := size_pattern hm even
  have left : n ≤ charge (low m) (pattern m n) := by
    rw [pattern,side,add_count,add_count,l];omega
  have right : n ≤ charge (high m) (pattern m n) := by
    rw [pattern,side,add_count,add_count,h];omega
  exact ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩

theorem alternating (hm : 4 ≤ m) (even : m=2*n+2) : ladder m (2*m-5) (pattern m n) := by
  intro t lo hi
  obtain ⟨a,b,_⟩ := heavy_counts hm even
  let i := (t-(m+1))/2
  have lt : i < n := by unfold i;omega
  have u : 0 < (pattern m n).count (m+2+2*i) := by
    apply List.count_pos_iff.mpr
    exact List.mem_append_right _ (List.mem_append_left _ ((in_strip ..).mpr ⟨i,lt,rfl⟩))
  have v : 0 < (pattern m n).count (2*m+3+2*i) := by
    apply List.count_pos_iff.mpr
    exact List.mem_append_right _ (List.mem_append_right _ ((in_strip ..).mpr ⟨i,lt,rfl⟩))
  unfold edge
  rcases (by unfold i;omega : t=m+1+2*i ∨ t=m+2+2*i) with e|e
  · rw [show m+2+2*i=t+1 by omega] at u
    rw [show 2*m+3+2*i=t+m+2 by omega] at v
    omega
  rw [show m+2+2*i=t by omega] at u
  rw [show 2*m+3+2*i=t+m+1 by omega] at v
  omega

theorem pattern_ok (hm : 4 ≤ m) (even : m=2*n+2) :
    distance m (2*m-5) (pattern m n) ∧ endCount m (pattern m n) = 2*m-6 := by
  obtain ⟨a,b,c,d,w,z⟩ := heavy_counts hm even
  obtain ⟨grp,l,h⟩ := full_pattern hm even
  refine ⟨sufficient hm ?_,by unfold endCount;omega⟩
  exact ⟨size_pattern hm even,grp,by omega,by omega,by omega,by omega,by omega,by omega,
    alternating hm even⟩
end Ladder
