import Binomial
import Advance

/- Replace the fixed odd upper bound by a moving divisibility target.
   This version works at every positive allowance. -/
namespace Window.Binary
open Window.K Window.Warning

theorem top (k : Nat) (hk : 0 < k) :
    2^k.log2 ≤ k ∧ k < 2*2^k.log2 := by
  constructor
  · exact (Nat.le_log2 (by omega : k ≠ 0)).mp (Nat.le_refl _)
  · have h := Nat.lt_log2_self (n:=k)
    rw [Nat.pow_succ'] at h
    exact h

theorem factorial_pos (k : Nat) : 0 < factorial k := by
  induction k with
  | zero => exact Nat.succ_pos _
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih

def span (k bits : Nat) := 2^(k.log2+bits)

-- Every interval one period long has a zero, even when other branches
-- are not invertible. Use just the branch of remainder zero.
theorem available (k u bits : Nat) (hk : 0 < k) :
    ∃ n, u ≤ n ∧ n < u+span k bits ∧ 2^bits ∣ ways n k := by
  obtain ⟨lo,hi⟩ := top k hk
  let p := 2^k.log2
  let Q := span k bits
  have qp : 0 < Q := Nat.two_pow_pos _
  have odd : Lift.response p 0 k % 2 = 1 := by
    unfold Lift.response
    rw [ite_eq_left lo,ways]
  let a := p*Lift.inverse k.log2 k 0 0 bits
  have z : 2^bits ∣ ways a k := by
    have t := Lift.reaches k.log2 k 0 bits 0 hi odd
    rw [Lift.column,Nat.zero_add,Nat.zero_mod] at t
    exact Nat.dvd_of_mod_eq_zero t
  have again (n i : Nat) : ways (n+Q*i) k % 2^bits = ways n k % 2^bits := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (Lift.period_upper k.log2 k bits hi (n+Q*i) (Nat.zero_le _)).trans ih
  let big := a+Q*u
  have ge : u ≤ big := Nat.le_trans (Nat.le_mul_of_pos_left _ qp) (Nat.le_add_left _ _)
  let t := big-u
  refine ⟨u+t%Q,by omega,Nat.add_lt_add_left (Nat.mod_lt _ qp) u,?_⟩
  have split : u+t%Q+Q*(t/Q)=big := by
    rw [Nat.add_assoc,Nat.mod_add_div]
    unfold t; omega
  exact Nat.dvd_of_mod_eq_zero ((again (u+t%Q) (t/Q)).symm.trans
    ((congrArg (fun n => ways n k % 2^bits) split).trans
      ((again a u).trans (Nat.mod_eq_zero_of_dvd z))))

def periodRows (k u bits : Nat) :=
  let M := factorial k * 2^bits
  (collect M (k.log2+bits) (trim M (build u k).1)).map (u+·)

theorem periodRows_iff (k u bits n : Nat) (lo : k ≤ u) :
    n ∈ periodRows k u bits ↔ u ≤ n ∧ n < u+span k bits ∧ 2^bits ∣ ways n k := by
  let M := factorial k * 2^bits
  have spec (x : Nat) :
      M ∣ eval x (trim M (build u k).1) ↔ 2^bits ∣ ways (u+x) k := by
    rw [Nat.dvd_iff_mod_eq_zero,eval_trim,(build_sound _ _ _ lo).1,←Nat.dvd_iff_mod_eq_zero]
    exact Nat.mul_dvd_mul_iff_left (factorial_pos k)
  unfold M at spec
  unfold periodRows
  dsimp only
  simp only [List.mem_map,collect_iff,spec]
  unfold span
  constructor
  · rintro ⟨x,⟨lt,dv⟩,rfl⟩
    exact ⟨by omega,by omega,dv⟩
  · rintro ⟨ge,lt,dv⟩
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ge
    exact ⟨x,⟨by omega,dv⟩,rfl⟩

def pick (stop : Nat) : List Nat → Nat
  | [] => stop
  | x::xs => min x (pick stop xs)

theorem pick_spec (stop : Nat) (xs : List Nat) :
    (pick stop xs = stop ∨ pick stop xs ∈ xs) ∧
    pick stop xs ≤ stop ∧ ∀ y, y ∈ xs → pick stop xs ≤ y := by
  induction xs with
  | nil => simp [pick]
  | cons x xs ih =>
    rw [pick]
    refine ⟨?_,Nat.le_trans (Nat.min_le_right _ _) ih.2.1,?_⟩
    · rcases Nat.le_total x (pick stop xs) with l|l
      · rw [Nat.min_eq_left l]
        exact Or.inr List.mem_cons_self
      · rw [Nat.min_eq_right l]
        exact ih.1.imp_right (List.mem_cons_of_mem _)
    · intro y h
      rcases List.mem_cons.mp h with e|hs
      · exact e ▸ Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih.2.2 y hs)

def first (k u bits : Nat) :=
  pick (u+span k bits) (periodRows k u bits)

theorem first_spec (k u bits : Nat) (hk : 0 < k) (lo : k ≤ u) :
    u ≤ first k u bits ∧ first k u bits < u+span k bits ∧
    2^bits ∣ ways (first k u bits) k ∧
    ∀ n, u ≤ n → 2^bits ∣ ways n k → first k u bits ≤ n := by
  have spec := pick_spec (u+span k bits) (periodRows k u bits)
  obtain ⟨n,u1,h1,h2⟩ := available k u bits hk
  have nn := spec.2.2 n ((periodRows_iff k u bits n lo).mpr ⟨u1,h1,h2⟩)
  have mem := spec.1.resolve_left (by omega)
  obtain ⟨l,a,d⟩ := (periodRows_iff k u bits _ lo).mp mem
  refine ⟨l,a,d,?_⟩
  intro t ge dv
  by_cases b : t < u+span k bits
  · exact spec.2.2 t ((periodRows_iff k u bits t lo).mpr ⟨ge,b,dv⟩)
  · exact Nat.le_trans spec.2.1 (Nat.le_of_not_gt b)

end Window.Binary
