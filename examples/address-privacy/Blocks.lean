import Turns

/- A block has an address for each label. Consecutive blocks share
   the last address of one with the first address of the next. -/
namespace Blocks
variable {k n : Nat}

structure Layout (k n : Nat) where
  site : Nat → Fin k → Nat
  edge : Nat → Fin k
  unique : ∀ t, t ≤ n → ∀ a b, site t a = site t b → a=b
  top : ∀ t, t < n → ∀ a, site t a ≤ site t (edge t)
  bottom : ∀ t, t < n → ∀ b, site t (edge t) ≤ site (t+1) b
  contact : ∀ t, t < n → site (t+1) (edge t) = site t (edge t)

variable (B : Layout k n)

theorem ordered {t} (p : t<n) (a b : Fin k) :
    B.site t a ≤ B.site (t+1) b := Nat.le_trans (B.top t p a) (B.bottom t p b)

theorem crosses {i t} (lt : i<t) (len : t≤n) (a b : Fin k) :
    B.site i a ≤ B.site t b := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : i=t
    · subst t
      exact ordered B (by omega) a b
    exact Nat.le_trans (ih (by omega) (by omega)) (ordered B (by omega) b b)

theorem different {t} (p : t<n) {a b : Fin k} (ne : a ≠ b) :
    B.site t a < B.site (t+1) b := by
  have l := B.top t p a
  have u := B.bottom t p b
  apply Nat.lt_of_not_ge
  intro fail
  have e := B.unique t (by omega) a (B.edge t) (by omega)
  have z := B.contact t p
  have w := B.unique (t+1) (by omega) (B.edge t) b (by omega)
  exact ne (e.trans w)

theorem earlier {i t} (lt : i<t) (len : t≤n) {a b : Fin k} (ne : a ≠ b) :
    B.site i a < B.site t b := by
  cases t with
  | zero => omega
  | succ t =>
    have e := different B (t:=t) (by omega) ne
    by_cases h : i=t
    · rwa [h]
    exact Nat.lt_of_le_of_lt (crosses B (t:=t) (by omega) (by omega) a a) e

theorem distinct {i t} (p : i≤n) (q : t≤n) {a b : Fin k}
    (eq : B.site i a = B.site t b) : a=b := by
  by_cases same : i=t
  · subst t
    exact B.unique i p a b eq
  apply Classical.byContradiction
  intro ne
  by_cases le : i<t
  · exact Nat.ne_of_lt (earlier B le q ne) eq
  exact Nat.ne_of_lt (earlier B (by omega) p (Ne.symm ne)) eq.symm

theorem rises {t} (p : t<n) {a} (ne : a ≠ B.edge t) :
    B.site t a < B.site (t+1) a := by
  have l := B.top t p a
  have u := B.bottom t p a
  exact Nat.lt_of_not_ge (fun h => ne (B.unique t (by omega) a _ (by omega)))

theorem spaced (hk : 2 ≤ k) : Turns.legal B.edge n := by
  intro t p e
  let a := Counts.other hk (B.edge t)
  have ne : a ≠ B.edge t := Counts.changes hk _
  have lo := B.bottom t (by omega) a
  have hi := B.top (t+1) p a
  have eq := B.contact t (by omega)
  rw [← e] at hi
  exact ne (B.unique (t+1) (by omega) a _ (by omega))

def places (a : Fin k) : Nat → List Nat
  | 0 => [B.site 0 a]
  | t+1 => if a=B.edge t then places a t else B.site (t+1) a :: places a t

theorem contains (a : Fin k) {t} (p : t≤n) (z : Nat) :
    z ∈ places B a t ↔ ∃ i, i≤t ∧ B.site i a=z := by
  induction t with
  | zero =>
    simp [places,eq_comm]
  | succ t ih =>
    have g := ih (by omega)
    rw [places]
    split
    · rename_i eq
      subst a
      rw [g]
      constructor
      · rintro ⟨i,r,h⟩
        exact ⟨i,by omega,h⟩
      · rintro ⟨i,r,h⟩
        by_cases e : i=t+1
        · subst i
          exact ⟨t,Nat.le_refl _,(B.contact t (by omega)).symm.trans h⟩
        exact ⟨i,by omega,h⟩
    · rw [List.mem_cons,g]
      constructor
      · rintro (e|⟨i,r,h⟩)
        · exact ⟨t+1,Nat.le_refl _,e.symm⟩
        exact ⟨i,by omega,h⟩
      · rintro ⟨i,r,h⟩
        by_cases e : i=t+1
        · subst i
          exact Or.inl h.symm
        exact Or.inr ⟨i,by omega,h⟩

theorem no_duplicates (a : Fin k) {t} (p : t≤n) :
    (places B a t).Nodup := by
  induction t with
  | zero => simp [places]
  | succ t ih =>
    rw [places]
    split
    · exact ih (by omega)
    · rename_i e
      refine List.nodup_cons.mpr ⟨?_,ih (by omega)⟩
      intro h
      obtain ⟨i,le,z⟩ := (contains B a (t:=t) (by omega) _).mp h
      have lt := rises B (t:=t) (by omega) e
      by_cases eq : i=t
      · subst i
        omega
      have := crosses B (i:=i) (t:=t) (by omega) (by omega) a a
      omega

theorem count (a : Fin k) (t : Nat) :
    (places B a t).length + Turns.uses B.edge t a = t+1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : a=B.edge t
    · simp [places,Turns.uses,Counts.unit,h] at ih ⊢
      omega
    simp [places,Turns.uses,Counts.unit,h]
    omega

end Blocks
