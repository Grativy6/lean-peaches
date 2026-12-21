import Init

/- Elementary finite sums and a maximum on finitely many labels. -/
namespace Counts

variable {k : Nat}

def total (f : Fin k → Nat) := ((List.finRange k).map f).sum

theorem constant (k m : Nat) : total (k:=k) (fun _ => m) = k*m := by
  have r : ∀ l : List (Fin k), (l.map fun _ => m).sum = l.length*m := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul]
      omega
  simpa [total] using r (List.finRange k)

theorem le {f g : Fin k → Nat} (p : ∀ a, f a ≤ g a) : total f ≤ total g := by
  unfold total
  generalize List.finRange k = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (p a) ih

theorem plus (f g : Fin k → Nat) :
    total (fun a => f a + g a) = total f + total g := by
  unfold total
  generalize List.finRange k = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons] at *
    omega

def unit (i a : Fin k) : Nat := if a=i then 1 else 0

theorem single (i : Fin k) : total (unit i) = 1 := by
  have r : ∀ l : List (Fin k), (l.map (unit i)).sum = l.count i := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.count_cons,unit,beq_iff_eq]
      omega
  rw [total,r,(List.nodup_finRange k).count,ite_eq_left (List.mem_finRange i)]

def one (i : Fin k) (n : Nat) (a : Fin k) := if a=i then n else 0

theorem weight (i : Fin k) (n : Nat) : total (one i n) = n := by
  induction n with
  | zero =>
    have e : one i 0 = fun _ => 0 := by funext a; simp [one]
    rw [e,constant,Nat.mul_zero]
  | succ n ih =>
    have e : one i (n+1) = fun a => one i n a + unit i a := by
      funext a
      by_cases h : a=i <;> simp [one,unit,h]
    rw [e,plus,ih,single]

theorem part (f : Fin k → Nat) (i : Fin k) : f i ≤ total f := by
  rw [← weight i (f i)]
  apply le
  intro a
  by_cases h : a=i <;> simp [one,h]

theorem two (f : Fin k → Nat) {i j} (ne : i ≠ j) :
    f i + f j ≤ total f := by
  have v : total (fun a => one i (f i) a + one j (f j) a) ≤ total f := by
    apply le
    intro a
    by_cases x : a=i
    · subst a
      simp [one,ne]
    by_cases y : a=j
    · subst a
      simp [one,ne.symm]
    simp [one,x,y]
  rwa [plus,weight,weight] at v

theorem zero {f : Fin k → Nat} (e : ∀ a, f a=0) : total f=0 := by
  rw [funext e,constant,Nat.mul_zero]

theorem strict {f g : Fin k → Nat} (p : ∀ a, f a ≤ g a)
    {i} (ne : f i < g i) : total f < total g := by
  have v : total (fun a => f a + unit i a) ≤ total g := by
    apply le
    intro a
    by_cases x : a=i
    · subst a
      simp [unit]; omega
    simp [unit,x,p]
  rw [plus,single] at v
  exact v

theorem same {f g : Fin k → Nat} (p : ∀ a, f a ≤ g a)
    (e : total f = total g) : f=g := by
  funext i
  exact Nat.le_antisymm (p i) (Nat.le_of_not_gt (fun h => Nat.ne_of_lt (strict p h) e))

theorem maximum {α : Type} (f : α → Nat) (l : List α) (base : α) :
    ∃ i, ∀ j ∈ l, f j ≤ f i := by
  induction l with
  | nil => exact ⟨base,by simp⟩
  | cons a l ih =>
    obtain ⟨i,h⟩ := ih
    by_cases v : f a ≤ f i
    · refine ⟨i,?_⟩
      intro j m
      rcases List.mem_cons.mp m with e|q
      · rwa [e]
      exact h j q
    · refine ⟨a,?_⟩
      intro j m
      rcases List.mem_cons.mp m with e|q
      · simp [e]
      exact Nat.le_trans (h j q) (by omega)

theorem top (pos : 0<k) (f : Fin k → Nat) : ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨i,h⟩ := maximum f (List.finRange k) ⟨0,pos⟩
  exact ⟨i,fun j => h j (List.mem_finRange _)⟩

def other (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩

theorem changes (hk : 2 ≤ k) (i : Fin k) : other hk i ≠ i := by
  unfold other
  split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega

end Counts
