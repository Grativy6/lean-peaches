import Std
namespace WireFrame
set_option maxHeartbeats 50000000
set_option maxRecDepth 22000

abbrev Seq := List Nat

def picks : Nat → Seq → List Seq
 | 0, _ => [[]]
 | _+1, [] => []
 | k+1, a::s => ((picks k s).map (a :: ·)) ++ picks (k+1) s

theorem enumerates {s t : Seq} (h : s.Sublist t) : s ∈ picks s.length t := by
  induction h with
  | slnil => exact List.mem_cons_self
  | @cons s t a h ih =>
    cases s with
    | nil => exact List.mem_cons_self
    | cons x xs =>
      rw [List.length_cons, picks]
      exact List.mem_append.mpr (.inr ih)
  | cons_cons a h ih =>
    rw [List.length_cons, picks]
    exact List.mem_append.mpr (.inl (List.mem_map_of_mem ih))

def orders : Nat → Seq → List Seq
 | 0, _ => [[]]
 | k+1, s => s.flatMap fun a => (orders k (s.erase a)).map (a :: ·)

theorem enumerates_orders {u v : Seq} (h : u.Perm v) : u ∈ orders u.length v := by
  induction u generalizing v with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [List.length_cons, orders]
    have m := h.subset List.mem_cons_self
    exact List.mem_flatMap.mpr ⟨x,m,List.mem_map_of_mem (ih (h.trans (List.perm_cons_erase m)).cons_inv)⟩

def trim (n : Nat) (s : Seq) := (List.range n).filter (fun i => decide (i ∈ s))

theorem sorted_law {s : Seq} {n : Nat} (h : s.Nodup) (p : ∀ i∈s, i<n) :
    s.Perm (trim n s) ∧ (trim n s).Sublist (List.range n) := by
  have sb : (trim n s).Sublist (List.range n) := List.filter_sublist
  refine ⟨(List.perm_ext_iff_of_nodup h (List.nodup_range.sublist sb)).mpr ?_,sb⟩
  intro a
  simp only [trim,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun m => ⟨p _ m,m⟩,And.right⟩

def bit (m i : Nat) := (m / (2^i)) % 2
def seen (s : Seq) (i : Nat) := (s.filter fun m => bit m i == 1).length
def rowcode (p : Seq) (m : Nat) := p.foldr (fun i x => bit m i + 2*x) 0
def Fits (k : Nat) (s : Seq) :=
  s.length=11 ∧ s.Nodup ∧ (∀ m∈s, m<2^k) ∧ (∀ j<k, seen s j=5)
def Rigid (k : Nat) (s : Seq) :=
  ∀ p : Seq, p.Perm (List.range k) → (s.map (rowcode p)).Perm s → ∀ m∈s, rowcode p m=m

theorem volume_bound {s : Seq} {n : Nat}
    (l : s.length=11) (h : s.Nodup) (p : ∀ i∈s, i<n) : 11≤n := by
  have ⟨e,g⟩ := sorted_law h p
  have a := e.length_eq
  have b := g.length_le
  rw [List.length_range] at b
  omega

theorem named_lower {k : Nat} {s : Seq} (h : Fits k s) : 4 ≤ k := by
  have e := volume_bound h.1 h.2.1 h.2.2.1
  apply Nat.le_of_not_lt
  intro a
  have u : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases u with rfl|rfl|rfl|rfl <;> simp at e

theorem sum_perm {s t : Seq} (p : s.Perm t) : s.sum=t.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp only [List.sum_cons];omega
  | trans _ _ ih j => exact ih.trans j

def Tallies (k : Nat) (s : Seq) :=
  s.length=11 ∧ s.Nodup ∧ (∀ m∈s, m<k+1) ∧ s.sum=5*k

theorem counts_lower {k : Nat} {s : Seq} (h : Tallies k s) : 11 ≤ k := by
  obtain ⟨l,d,p,bill⟩ := h
  have floor := volume_bound l d p
  apply Nat.le_of_not_lt
  intro a
  have eq : k=10 := by omega
  subst k
  obtain ⟨e,g⟩ := sorted_law d p
  have t := g.eq_of_length (by rw [← e.length_eq,l,List.length_range])
  rw [sum_perm e,t] at bill
  exact (by decide : (List.range 11).sum ≠ 5*10) bill
end WireFrame
