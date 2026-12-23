import Budget
import TapeDegree

namespace Window.Delay
open Window.Narrow Window.Warning Finset

-- This tree depends on coefficients alone. Some surviving disks
-- may already have constant depth. Keeping them is safe.
def branches (k : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | d+1 => (Window.Narrow.splitAt d (branches k d)).filter fun r => 0<weight k (d+1) r

theorem parent_pos {k d r : ℕ} (lt : r<2^(d+1)) (u : 0<room k (d+1) r) :
    0<room k d (r%2^d) := by
  have h := trade k d (r%2^d)
  rcases two_halves _ _ lt with e|e <;> rw [e] at u <;> omega

theorem branches_iff {k : ℕ} (hk : 0<k) (d r : ℕ) :
    r∈branches k d ↔ r<2^d ∧ 0<room k d r := by
  induction d generalizing r with
  | zero =>
    simp only [branches,List.mem_singleton,pow_zero,Nat.lt_one_iff]
    exact ⟨fun eq => ⟨eq,by rw [eq,headroom];exact hk⟩,And.left⟩
  | succ d ih =>
    rw [branches,List.mem_filter,split_iff (fun i h => ((ih i).mp h).1) r,ih,
        decide_eq_true_eq,weight_eq]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,Nat.mod_lt _ (Nat.two_pow_pos _),parent_pos h.1 h.2⟩,h.2⟩⟩

theorem branch_order {k : ℕ} (hk : 0<k) (d : ℕ) :
    (branches k d).Pairwise (·<·) := by
  induction d with
  | zero => simp [branches]
  | succ d ih =>
    rw [branches,Window.Narrow.splitAt]
    apply List.Pairwise.filter
    refine List.pairwise_append.mpr ⟨ih,ih.map _ (fun _ _ h => Nat.add_lt_add_right h _),?_⟩
    intro r a x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have := ((branches_iff hk _ _).mp a).1
    omega

theorem varying_kept {k d r : ℕ} (hk : 0<k) (m : Mixed k d r) :
    r∈branches k d :=
  (branches_iff hk _ _).mpr ⟨lower m,((positive_iff (lower m)).mpr m).trans_le (price_one _ _ _)⟩

theorem charge_kept {k : ℕ} (hk : 0<k) (d : ℕ) :
    ∑ r∈(branches k d).toFinset, room k d r=available k d := by
  rw [available]
  apply sum_subset
  · exact fun r h => mem_range.mpr ((branches_iff hk _ _).mp (List.mem_toFinset.mp h)).1
  · intro r a b
    exact Nat.eq_zero_of_not_pos fun pos =>
      b (List.mem_toFinset.mpr ((branches_iff hk _ _).mpr ⟨mem_range.mp a,pos⟩))

theorem length_bound {k : ℕ} (hk : 0<k) (d : ℕ) :
    (branches k d).length ≤ available k d := by
  rw [←List.toFinset_card_of_nodup (branch_order hk d).nodup,←charge_kept hk d]
  simpa using (sum_le_sum (s:=(branches k d).toFinset) (f:=fun _ => 1) (g:=room k d)
    fun r h => show 1≤room k d r from ((branches_iff hk _ _).mp (List.mem_toFinset.mp h)).2)

theorem delay_subsidy {k : ℕ} (hk : 0<k) (d : ℕ) :
    (branches k d).length + (hidden k d).length ≤ available k d := by
  let s := (branches k d).toFinset
  let t := (hidden k d).toFinset
  have sub : t ⊆ s := by
    intro r a
    have mem := (List.mem_filter.mp (List.mem_toFinset.mp a)).1
    exact List.mem_toFinset.mpr (varying_kept hk ((active_iff hk _ _).mp mem))
  have price (r : ℕ) (hr : r∈s) : 1+(if r∈t then 1 else 0) ≤ room k d r := by
    have u := ((branches_iff hk _ _).mp (List.mem_toFinset.mp hr)).2
    split
    · rename_i h
      obtain ⟨a,b⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
      have p := cost_positive hk a
      have v : delay k d r ≠ 1 := fun eq => (immediate _ _ _).mp eq (beq_iff_eq.mp b)
      have := price_one k d r
      omega
    · omega
  have e := sum_le_sum price
  have f : s.filter (·∈t)=t := by ext x; rw [mem_filter]; exact and_iff_right_of_imp fun h => sub h
  rw [sum_add_distrib,←sum_filter,f,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at e
  rw [hidden,←List.toFinset_card_of_nodup (branch_order hk d).nodup,
    ←List.toFinset_card_of_nodup ((distinct hk d).filter _),←charge_kept hk d]
  exact e

end Window.Delay
