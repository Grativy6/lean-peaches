import Cross
namespace TwoDesks

/-- Count names in a class and in a prefix of the alphabet. -/
def tally (c : Code) (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => tally c p t + if p (c t) then 1 else 0
def count (c : Code) (N u : Nat) := tally c (fun x => decide (x=u)) N
def below (c : Code) (N u : Nat) := tally c (fun x => decide (x<u)) N
def bounded (N d : Nat) (c : Code) := ∀ u, count c N u ≤ d
def lone (N : Nat) (c : Code) (i : Nat) := ∀ j < N, c j = c i → j = i

theorem split_count (c : Code) (N u : Nat) :
    below c N (u+1) = below c N u + count c N u := by
  unfold below count
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,tally]
    simp only [decide_eq_true_eq]
    split <;> split <;> split <;> omega

theorem no_letters (c : Code) (N : Nat) : below c N 0 = 0 := by
  unfold below
  induction N with
  | zero => rfl
  | succ n ih => rw [tally,ih];simp

theorem all_letters {N m : Nat} {c : Code} (s : small N m c) : below c N m = N := by
  unfold below
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [tally,ih (fun i hi => s i (by omega))]
    simp [s n (by omega)]

theorem once (c : Code) (N u : Nat) (one : ∀ i j, i<j → j<N → c i=u → c j=u → False) :
    count c N u ≤ 1 := by
  unfold count
  induction N with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [tally]
    by_cases e : c n = u
    · have none (m : Nat) (l : m ≤ n) : tally c (fun x => decide (x=u)) m = 0 := by
        induction m with
        | zero => rfl
        | succ m step =>
          have bad : c m ≠ u := fun v => one m n l (by omega) v e
          simp [tally,bad,step (by omega)]
      simp [none n (by omega),e]
    · have t := ih (fun i j a b => one i j a (by omega))
      simpa [e] using t

theorem ballot_capacity {N h : Nat} {c : Code} (pos : 0 < h) (s : tight N h c) :
    bounded N (width N h) c := by
  intro u
  let d := width N h
  let code : Code := fun i => if c i = u then slot N h c i else d
  have one (z : Nat) (l : z < d) : count code N z ≤ 1 := by
    apply once
    intro i j a b ei ej
    unfold code at ei ej
    split at ei <;> split at ej
    · exact slot_ne s a b (by omega) (by omega)
    all_goals omega
  have top (m : Nat) (l : m ≤ d) : below code N m ≤ m := by
    induction m with
    | zero => rw [no_letters];omega
    | succ m ih => rw [split_count]; exact Nat.add_le_add (ih (by omega)) (one m l)
  have eq (n : Nat) (l : n ≤ N) : count c n u = below code n d := by
    unfold count below
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [tally,tally,ih (by omega)]
      have fit : slot N h c n < d := slot_lt pos l
      by_cases e : c n = u <;> simp [code,e,fit]
  rw [eq N (Nat.le_refl _)]
  exact top _ (Nat.le_refl _)

/-- The previous and first occurrence both matter at the circular seam. -/
theorem seat_capacity {N h : Nat} {c : Code} (pos : 0 < h) (space : h ≤ N)
    (sp : apart N h c) : bounded N (N/h) c := by
  intro u
  have ends (n : Nat) (l : n ≤ N) : count c n u = 0 ∨
      ∃ i j, i ≤ j ∧ j < n ∧ c i = u ∧ c j = u ∧ i + count c n u * h ≤ j+h := by
    unfold count
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [tally]
      by_cases e : c n = u
      · simp only [e,decide_true,ite_true,Nat.succ_mul]
        right
        rcases ih (by omega) with z|⟨i,j,a,b,r,t,v⟩
        · exact ⟨n,n,by omega,by omega,e,e,by simp [z]⟩
        · have gap := sp j n b l (t.trans e.symm)
          exact ⟨i,n,by omega,by omega,r,e,by omega⟩
      · simp [e]
        rcases ih (by omega) with z|⟨i,j,a,b,r,t,v⟩
        · exact Or.inl z
        · exact Or.inr ⟨i,j,a,by omega,r,t,v⟩
  apply (Nat.le_div_iff_mul_le pos).mpr
  rcases ends N (by omega) with z|⟨i,j,a,b,r,t,v⟩
  · simp [z]
  by_cases e : i=j
  · omega
  have := sp i j (by omega) b (r.trans t.symm)
  omega

/-- Two singleton labels would each leave d-1 unused places. -/
theorem holes {N d m u v : Nat} {c : Code} (fit : small N m c) (cap : bounded N d c)
    (a : u < m) (b : v < m) (ne : u ≠ v) (x : count c N u ≤ 1) (y : count c N v ≤ 1) :
    N+(d-1)+(d-1) ≤ m*d := by
  have h (s : Nat) : below c N s + (if u<s then d-1 else 0) +
      (if v<s then d-1 else 0) ≤ s*d := by
    induction s with
    | zero => simp [no_letters]
    | succ s ih =>
      rw [split_count,Nat.succ_mul]
      have z := cap s
      have lt (t : Nat) (ne : t ≠ s) : (if t < s+1 then d-1 else 0) = (if t < s then d-1 else 0) := by
        split <;> split <;> omega
      by_cases e : u=s
      · subst u; rw [lt v ne.symm];simp only [Nat.lt_succ_self,ite_true,Nat.lt_irrefl,ite_false] at ih ⊢;omega
      rw [lt u e]
      by_cases f : v=s
      · subst v;simp only [Nat.lt_succ_self,ite_true,Nat.lt_irrefl,ite_false] at ih ⊢;omega
      rw [lt v f];omega
  simpa [a,b,all_letters fit] using h m
end TwoDesks
