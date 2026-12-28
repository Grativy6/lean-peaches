import ThreeMarks

namespace PrivateLabels
open Layouts ThreeMarks
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192



-- A shared event is retained once, irrespective of how many rows supply it.
def pool : List Nat → Nat
  | [] => 0
  | x::xs => x ||| pool xs

def drops : List Nat → List (List Nat)
  | [] => []
  | x::xs => xs :: (drops xs).map (x :: ·)

def Bounded (xs : List Nat) := ∀ x, x∈xs → x<2048
def view (k : Nat) (xs : List Nat) := pool xs &&& k
def Matters (k : Nat) (xs : List Nat) := ∀ ys, ys∈drops xs → view k ys ≠ view k xs

theorem bounded_law (xs : List Nat) (ok : Bounded xs) : pool xs < 2048 := by
  induction xs with
  | nil => exact Nat.zero_lt_succ _
  | cons x xs ih =>
    exact cap_law _ _ (ok x (by simp)) (ih (fun t h => ok t (List.mem_cons_of_mem x h)))

theorem append_law (xs ys : List Nat) : pool (xs++ys)=pool xs ||| pool ys := by
  induction xs with
  | nil => simp [pool]
  | cons a xs ih => simp only [List.cons_append,pool,ih,Nat.or_assoc]

theorem row_law (x : Nat) (xs : List Nat) (h : x∈xs) : subset x (pool xs)=true := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with e|t
    · subst y; exact left_law _ _
    exact trans_law (ih t) (right_law _ _)

theorem union_law (u v k : Nat) (h : subset u k=true) (j : subset v k=true) :
    subset (u ||| v) k=true := by
  unfold subset at *
  rw [Nat.and_or_distrib_right,beq_iff_eq.mp h,beq_iff_eq.mp j]
  exact beq_self_eq_true _

theorem monotone_law (xs ys : List Nat) (h : ∀ t, t∈xs → t∈ys) :
    subset (pool xs) (pool ys)=true := by
  induction xs with
  | nil => simp [subset,pool]
  | cons x xs ih =>
    exact union_law _ _ _ (row_law _ _ (h x (by simp))) (ih (fun t i => h t (List.mem_cons_of_mem x i)))

theorem drop_law (xs : List Nat) (t : Nat) (h : t∈xs) :
    ∃ ys, ys∈drops xs ∧ ∀ x, x∈xs → x≠t → x∈ys := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rcases List.mem_cons.mp h with e|i
    · subst z
      refine ⟨zs,by simp [drops],?_⟩
      intro x j k
      exact (List.mem_cons.mp j).resolve_left k
    obtain ⟨ys,m,r⟩ := ih i
    refine ⟨z::ys,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ys,m,rfl⟩),?_⟩
    intro x j k
    rcases List.mem_cons.mp j with a|b
    · exact List.mem_cons.mpr (Or.inl a)
    exact List.mem_cons_of_mem _ (r _ b k)

theorem sub_law (xs ys : List Nat) (h : ys∈drops xs) : ∀ t, t∈ys → t∈xs := by
  induction xs generalizing ys with
  | nil => simp [drops] at h
  | cons x xs ih =>
    rw [drops] at h
    rcases List.mem_cons.mp h with rfl|m
    · exact fun t j => List.mem_cons_of_mem _ j
    obtain ⟨r,g,rfl⟩ := List.mem_map.mp m
    intro t j
    rcases List.mem_cons.mp j with e|k
    · exact List.mem_cons.mpr (Or.inl e)
    exact List.mem_cons_of_mem _ (ih r g t k)

theorem tail_law (k x : Nat) (xs : List Nat) (h : Matters k (x::xs)) : Matters k xs := by
  intro ys mem eq
  apply h (x::ys) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ys,mem,rfl⟩))
  unfold view at *
  rw [pool,pool,Nat.and_or_distrib_right,Nat.and_or_distrib_right,eq]

theorem step_law (k x : Nat) (xs : List Nat) (small : k<2048) (h : Matters k (x::xs)) :
    weight (view k xs) < weight (view k (x::xs)) := by
  apply grow_law _ _ (Nat.lt_of_le_of_lt Nat.and_le_right small)
    (Nat.lt_of_le_of_lt Nat.and_le_right small) _ (h _ (by simp [drops]))
  rw [pool,Nat.and_or_distrib_right]
  exact right_law _ _

theorem count_law (k : Nat) (xs : List Nat) (small : k<2048) (h : Matters k xs) :
    xs.length ≤ weight (view k xs) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have a := step_law k x xs small h
    have b := ih (tail_law _ _ _ h)
    rw [List.length_cons]
    omega

theorem price_law (k d : Nat) (xs : List Nat) (small : k<2048) (h : Matters k xs)
    (pos : xs ≠ []) (width : ∀ x, x∈xs → d ≤ weight (x &&& k)) :
    xs.length+d ≤ weight (view k xs)+1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs=[]
    · subst xs
      have z := width x (by simp)
      simp only [view,pool,Nat.or_zero,List.length_cons,List.length_nil]
      omega
    have a := step_law k x xs small h
    have b := ih (tail_law _ _ _ h) e (fun y u => width y (List.mem_cons_of_mem x u))
    rw [List.length_cons]
    omega

theorem full_law (k : Nat) (xs : List Nat) (s : subset k (pool xs)=true) : view k xs=k := by
  unfold subset at s
  unfold view
  rw [Nat.and_comm]
  exact beq_iff_eq.mp s

theorem row_view_law (x : Nat) (xs : List Nat) (h : x∈xs) : x &&& pool xs=x := by
  exact beq_iff_eq.mp (row_law x xs h)
end PrivateLabels
