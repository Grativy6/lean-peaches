import Counts

/- A schedule names which label can reuse an address between turns.
   n boundaries correspond to n+1 requests. -/
namespace Turns
open Counts
variable {k : Nat}

def legal (s : Nat → Fin k) (n : Nat) := ∀ t, t+1<n → s t ≠ s (t+1)

def uses (s : Nat → Fin k) : Nat → Fin k → Nat
  | 0 => fun _ => 0
  | n+1 => fun a => uses s n a + unit (s n) a

theorem agree {s r : Nat → Fin k} {n} (h : ∀ i, i<n → s i=r i) :
    uses s n = uses r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i p => h i (by omega))
    funext a
    rw [uses,uses,e,h n (by omega)]

theorem sum (s : Nat → Fin k) (n : Nat) : total (uses s n) = n := by
  induction n with
  | zero => exact Counts.zero (fun _ => rfl)
  | succ n ih => rw [uses,plus,ih,single]

theorem spaced {s : Nat → Fin k} {n} (ok : legal s n) (a : Fin k) :
    2 * uses s n a ≤ n+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [uses]
    | 1 => simp [uses,unit]; split <;> omega
    | n+2 =>
      have b := ih n (by omega) (fun t p => ok t (by omega))
      have ne := ok n (by omega)
      rw [uses,uses]
      unfold unit
      by_cases f : a=s n
      · subst a
        simp [ne] <;> omega
      simp only [ite_eq_right f]
      split <;> omega

def remove (f : Fin k → Nat) (i a : Fin k) := if a=i then f a-1 else f a

theorem remove_lt {f : Fin k → Nat} {i} (pos : 0 < f i) :
    total (remove f i) + 1 = total f := by
  have e : (fun a => remove f i a + unit i a) = f := by
    funext a
    by_cases h : a=i
    · subst a
      simp [remove,unit] <;> omega
    simp [remove,unit,h]
  rw [← single i,← plus,e]

/-- Reserve the last boundary. If one label occupies more than half
    the remaining places, it must be used now. Otherwise, when all
    slots are committed choose a needed label other than the banned one. -/
theorem last (hk : 2 ≤ k) {n} (d : Fin k → Nat) (ban : Option (Fin k))
    (room : total d ≤ n+1) (individual : ∀ i, 2*d i ≤ n+2)
    (free : ∀ i, ban=some i → 2*d i ≤ n+1) :
    ∃ x, ban ≠ some x ∧ total (remove d x) ≤ n ∧
      (∀ i, 2*remove d x i ≤ n+1) ∧ 2*remove d x x ≤ n := by
  have pay : ∀ x, 0 < d x → total (remove d x) ≤ n := by
    intro x h
    have v := remove_lt h
    omega
  have low : ∀ x, 2*remove d x x ≤ n := by
    intro x
    have := individual x
    simp [remove] <;> omega
  by_cases heavy : ∃ x, n+1 < 2*d x
  · obtain ⟨x,h⟩ := heavy
    refine ⟨x,fun b => Nat.not_lt_of_ge (free x b) h,pay x (by omega),?_,low x⟩
    intro i
    by_cases e : i=x
    · subst i
      exact Nat.le_trans (low x) (by omega)
    have z := two d e
    simp only [remove,ite_eq_right e]
    omega
  have cap : ∀ i, 2*d i ≤ n+1 := fun i => Nat.le_of_not_gt (fun e => heavy ⟨i,e⟩)
  have pick : ∃ x, ban ≠ some x ∧ (total d ≤ n ∨ 0 < d x) := by
    by_cases slack : total d ≤ n
    · cases ban with
      | none => exact ⟨⟨0,by omega⟩,by simp,Or.inl slack⟩
      | some b => exact ⟨other hk b,by simp [(changes hk b).symm],Or.inl slack⟩
    apply Classical.byContradiction
    intro no
    have silent : ∀ x, ban ≠ some x → d x=0 := by
      intro x b
      exact Nat.eq_zero_of_not_pos (fun v => no ⟨x,b,Or.inr v⟩)
    cases ban with
    | none =>
      have v := Counts.zero (f:=d) (fun x => silent x (by simp))
      omega
    | some b =>
      have e : d = one b (d b) := by
        funext a
        by_cases h : a=b
        · simp [one,h]
        simp [one,h,silent a (by simp [Ne.symm h])]
      have g : total d = d b := by
        calc total d = total (one b (d b)) := congrArg total e
             _ = d b := weight b _
      have := cap b
      omega
  obtain ⟨x,b,h⟩ := pick
  have dec : ∀ i, remove d x i ≤ d i := by
    intro i
    unfold remove
    split <;> omega
  exact ⟨x,b,h.elim (fun w => Nat.le_trans (Counts.le dec) w) (pay x),
    fun i => Nat.le_trans (Nat.mul_le_mul_left 2 (dec i)) (cap i),low x⟩

theorem schedule (hk : 2 ≤ k) (n : Nat) (d : Fin k → Nat) (ban : Option (Fin k))
    (room : total d ≤ n) (individual : ∀ i, 2*d i ≤ n+1)
    (free : ∀ i, ban=some i → 2*d i ≤ n) :
    ∃ s : Nat → Fin k, legal s n ∧ (∀ t, t+1=n → ban ≠ some (s t)) ∧
      ∀ i, d i ≤ uses s n i := by
  induction n generalizing d ban with
  | zero =>
    refine ⟨fun _ => ⟨0,by omega⟩,fun _ h => by omega,fun _ h => by omega,?_⟩
    intro i
    have := part d i
    omega
  | succ n ih =>
    obtain ⟨x,p,l,q,r⟩ := last hk d ban room individual free
    have prev : ∀ i, some x=some i → 2*remove d x i ≤ n := by
      intro i h
      cases h
      exact r
    obtain ⟨s,h,v,c⟩ := ih (remove d x) (some x) l q prev
    let next := fun t => if t=n then x else s t
    have prevEq : ∀ t, t<n → next t=s t := fun t g => ite_eq_right (by omega)
    have eq : next n=x := by simp [next]
    refine ⟨next,?_,?_,?_⟩
    · intro t m
      rw [prevEq t (by omega)]
      by_cases e : t+1=n
      · rw [e,eq]
        exact fun bad => v t e (congrArg some bad.symm)
      rw [prevEq (t+1) (by omega)]
      exact h t (by omega)
    · intro t e
      rw [show t=n by omega,eq]
      exact p
    · intro i
      have u := c i
      simp only [uses,agree prevEq,eq]
      by_cases e : i=x
      · subst i
        simp [remove,unit] at u ⊢
        omega
      simpa [remove,unit,e] using u

theorem criterion (hk : 2 ≤ k) (n : Nat) (d : Fin k → Nat) :
    (∃ s : Nat → Fin k, legal s n ∧ ∀ i, d i ≤ uses s n i) ↔
      total d ≤ n ∧ ∀ i, 2*d i ≤ n+1 := by
  constructor
  · rintro ⟨s,h,q⟩
    exact ⟨Nat.le_trans (Counts.le q) (Nat.le_of_eq (sum s n)),fun i =>
      Nat.le_trans (Nat.mul_le_mul_left 2 (q i)) (spaced h i)⟩
  · rintro ⟨l,q⟩
    obtain ⟨s,h,_,r⟩ := schedule hk n d none l q (by simp)
    exact ⟨s,h,r⟩

end Turns
