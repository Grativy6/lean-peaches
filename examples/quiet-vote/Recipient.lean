import Units

/- When a single unit remains, it cannot be split across a row with
   several patterns. There are precisely two rows with one pattern. -/
noncomputable section
namespace Recipient
open Pattern Flow Reserve Units Floor Finset
variable {w : Rates} {N D j : ℕ}

def surplus (w : Rates) (N j D i : ℕ) :=
  (size i:ℝ) * (D * (w N i-w N j))

theorem audit (h : Law w) (N j D : ℕ) :
    ∑ i ∈ range (N+1), surplus w N j D i = D * excess w N j := by
  have e : ∀ i, surplus w N j D i =
      D*((size i:ℝ)*w N i) - D*((size i:ℝ)*w N j) := by
    intro i
    unfold surplus
    ring
  simp only [e,sum_sub_distrib,← mul_sum]
  have v := total_one h N
  unfold mass at v
  rw [v,← sum_mul,← Nat.cast_sum,total,excess,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem solitary (h : Law w) (d : counted w N D) (m : light w N j)
    (single : (D:ℝ)*excess w N j=1) :
    ∃ a, (a=0 ∨ a=1) ∧ a≤N ∧ ∀ i, i≤N →
      D * (w N i - w N j) = if i=a then (1:ℝ) else 0 := by
  let s := surplus w N j D
  have sum : ∑ i ∈ range (N+1), s i = 1 := (audit h _ _ _).trans single
  have z : (0:ℝ) < D := by exact_mod_cast d.1
  have ne : ∀ i ∈ range (N+1), 0≤s i := by
    intro i l
    exact mul_nonneg (size_pos i).le (mul_nonneg z.le
      (sub_nonneg.mpr (m.2 i (Nat.le_of_lt_succ (mem_range.mp l)))))
  have witness : ∃ i ∈ range (N+1), 0<s i := by
    by_contra! bad
    have g := sum_eq_zero (s:=range (N+1)) (f:=s)
      (fun i u => le_antisymm (bad i u) (ne i u))
    linarith
  obtain ⟨a,u,pos⟩ := witness
  have bound : s a ≤ 1 := (single_le_sum ne u).trans_eq sum
  have v := Nat.le_of_lt_succ (mem_range.mp u)
  have g : 1 ≤ (D:ℝ)*(w N a - w N j) := by
    obtain ⟨x,r⟩ := d.2 a v
    obtain ⟨y,p⟩ := d.2 j m.1
    have gt : 0 < (D:ℝ)*(w N a-w N j) := pos_of_mul_pos_right pos (size_pos _).le
    rw [mul_sub,r,p] at gt ⊢
    have lt : y<x := by exact_mod_cast (sub_pos.mp gt)
    have t : (y:ℝ)+1 ≤ x := by exact_mod_cast lt
    linarith
  have one : size a ≤ 1 := by
    have t : (size a:ℝ) ≤ 1 :=
      (le_mul_of_one_le_right (size_pos a).le g).trans bound
    exact_mod_cast t
  have index : a=0 ∨ a=1 := by
    match a with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | n+2 =>
      rw [size] at one
      have p : 2 ≤ (2:ℕ)^(n+1) := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 1≤n+1)
      omega
  have unit : size a=1 := by rcases index with rfl|rfl <;> rfl
  have eq : s a=1 := by
    refine le_antisymm bound ?_
    simpa [s,surplus,unit] using g
  refine ⟨a,index,v,?_⟩
  intro i l
  by_cases e : i=a
  · subst i
    simpa [s,surplus,unit] using eq
  have g0 := add_sum_erase (range (N+1)) s u
  have hi : i∈ (range (N+1)).erase a :=
    mem_erase.mpr ⟨e,mem_range.mpr (Nat.lt_succ_of_le l)⟩
  have b := single_le_sum (f:=s) (fun i p => ne _ (mem_of_mem_erase p)) hi
  have zero : s i=0 := le_antisymm (by linarith) (ne i (mem_of_mem_erase hi))
  rw [ite_eq_right e]
  exact (mul_eq_zero.mp zero).resolve_left (size_pos _).ne'

theorem quiet_if_first (h : Law w) (d : counted w N D) (m : light w N j)
    (single : (D:ℝ)*excess w N j=1) (Npos : 0<N) (order : w N 1≤w N 0) :
    ∀ x, forcesAt w N 0 x ↔ x≤1/(D:ℝ) := by
  obtain ⟨a,e,_,f⟩ := solitary h d m single
  have q := f 0 (by omega)
  have r := f 1 Npos
  have z : (0:ℝ) < D := by exact_mod_cast d.1
  have g : a=0 := by
    rcases e with e|e
    · exact e
    subst a
    rw [ite_eq_right (by decide : (0:ℕ)≠1)] at q
    rw [ite_eq_left rfl] at r
    nlinarith [mul_le_mul_of_nonneg_left order z.le]
  subst a
  have v : w N 0-w N j=1/(D:ℝ) := by
    rw [eq_div_iff z.ne',mul_comm]
    exact q
  intro x
  rw [row_floor h m (Nat.zero_le _),size,Nat.cast_one,one_mul,v]

end Recipient
