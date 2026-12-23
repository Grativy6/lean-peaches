import FalseAlarms

namespace Window.Meters
open Window.K Window.Warning
variable {k n x s u m : ℕ}

-- Count memberships of individual labels across all legal subsets.
theorem last_label (n k : ℕ) :
    (n+1)*ways n k ≤ (k+1)*ways (n+1) (k+1) := by
  induction k with
  | zero => rw [zero_limit,one_count];omega
  | succ k ih =>
    have p : (n+1)*K.choose n (k+1)=(k+2)*K.choose (n+1) (k+2) := (adjacent n (k+1)).symm
    rw [increment,increment (n+1) (k+1),Nat.mul_add,p,Nat.mul_add (k+1+1)]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_right _ (by omega))) le_rfl

theorem block_step (hk : 0<k) (n s : ℕ) :
    (n+1)*ways (n+s) k ≤ (n+1)*ways n k + s*k*ways (n+s) k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction s with
  | zero => simp
  | succ s ih =>
    have a := (Nat.mul_le_mul_right (ways (n+s) r) (by omega : n+1≤n+s+1)).trans
      (last_label (n+s) r)
    have b := Nat.mul_le_mul_left (s*(r+1)) (ways_mono_runs (r+1) (n+s) (n+s+1) (by omega))
    have e : (n+1)*ways (n+s.succ) (r+1) =
        (n+1)*ways (n+s) (r+1)+(n+1)*ways (n+s) r := by
      rw [show n+s.succ=n+s+1 by omega,ways,Nat.mul_add]
    rw [e]
    change _ ≤ _ + (s+1)*(r+1)*ways (n+s+1) (r+1)
    nlinarith only [ih,a,b]

theorem within_step (hk : 0<k) {K B : ℕ} (high : (K+1)*(s*k) < n+1)
    (start : ways n k≤B) (finish : B<ways (n+s) k) :
    K*(ways (n+s) k-B)<B := by
  have growth := block_step hk n s
  have first := Nat.mul_le_mul_left (n+1) start
  let y := ways (n+s) k
  have size : (n+1)*(y-B) ≤ s*k*y := by
    unfold y
    rw [Nat.mul_sub]
    omega
  have witness := (Nat.mul_lt_mul_of_pos_right high (by unfold y;omega : 0<y-B)).trans_le size
  have small : (K+1)*(y-B)<y :=
    Nat.lt_of_mul_lt_mul_left (by exact (show s*k*((K+1)*(y-B))=(K+1)*(s*k)*(y-B) by ring).trans_lt witness : s*k*((K+1)*(y-B))<s*k*y)
  change K*(y-B)<B
  rw [Nat.add_mul,one_mul] at small
  unfold y at *
  omega

theorem unbounded (hk : 0<k) (n : ℕ) : n+1≤ways n k := by
  have h : Monotone (ways n) :=
    monotone_nat_of_le_succ (fun i => by rw [increment];omega)
  rw [←one_count]
  exact h hk

theorem cross (hk : 0<k) (ps : 0<s) (K B : ℕ) (high : (K+1)*(s*k)<n+1)
    (low : ways n k≤B) :
    ∃ y, n≤y ∧ y ≡ n [MOD s] ∧ B<ways y k ∧ K*(ways y k-B)<B := by
  have grows : ∃ i, B<ways (n+i*s) k := by
    refine ⟨B,lt_of_lt_of_le ?_ (unbounded hk _)⟩
    have := Nat.le_mul_of_pos_right B ps
    omega
  let i := Nat.find grows
  have top : B<ways (n+i*s) k := Nat.find_spec grows
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by
    intro e;rw [e,zero_mul,add_zero] at top;omega)
  have prev : ways (n+j*s) k≤B :=
    le_of_not_gt (Nat.find_min grows (by change j < i;omega : j < Nat.find grows))
  rw [e,Nat.succ_mul,←Nat.add_assoc] at top
  refine ⟨n+j*s+s,by omega,?_,top,within_step hk (by omega) prev top⟩
  rw [Nat.ModEq,Nat.add_mod_right,Nat.add_mul_mod_self_right]

end Window.Meters
