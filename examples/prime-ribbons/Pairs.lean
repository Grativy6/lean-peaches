import Repeat

/-! Count the ordered pairs 3 before 2 in an arbitrary list of 2s and 3s.
This works with *any* planar assignment, including a singular one. -/
noncomputable section
namespace PrimeRibbon

structure Counts where
  twos : ℕ
  threes : ℕ
  inv : ℕ
deriving DecidableEq, Repr

def countStep (x : Counts) (i : ℕ) : Counts :=
  if i = 2 then ⟨x.twos+1, x.threes, x.inv+x.threes⟩
  else ⟨x.twos,x.threes+1,x.inv⟩

def census (xs : List ℕ) : Counts := xs.foldl countStep ⟨0,0,0⟩

def model (p q : Pt) (x : Counts) : Pt × ℝ :=
  (((x.twos:ℝ)*p.1+x.threes*q.1, (x.twos:ℝ)*p.2+x.threes*q.2),
    ((x.twos:ℝ)*x.threes/2-x.inv)*det p q)

theorem pairs (f : ℕ → Pt) (xs : List ℕ) (h : ∀ i ∈ xs, i=2 ∨ i=3) :
    traceArea f xs = model (f 2) (f 3) (census xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp [traceArea,model,census]; rfl
  | append_singleton xs i ih =>
    have hi := h i (by simp)
    specialize ih (fun j hj => h j (by simp [hj]))
    unfold traceArea at ih ⊢
    rw [List.foldl_append, ih]
    have e : census (xs ++ [i]) = countStep (census xs) i := by
      simp [census]
    rw [e]
    rcases hi with rfl|rfl <;>
      ext <;> simp [countStep,model,det] <;> ring

theorem same_census (f : ℕ → Pt) (xs ys : List ℕ)
    (hx : ∀ i ∈ xs, i=2 ∨ i=3) (hy : ∀ i ∈ ys, i=2 ∨ i=3)
    (e : census xs=census ys) : traceArea f xs = traceArea f ys := by
  rw [pairs f xs hx,pairs f ys hy,e]

theorem same_inversions (f : ℕ → Pt) (xs ys : List ℕ)
    (hx : ∀ i ∈ xs, i=2 ∨ i=3) (hy : ∀ i ∈ ys, i=2 ∨ i=3)
    (ht : (census xs).twos=(census ys).twos)
    (hu : (census xs).threes=(census ys).threes)
    (nz : det (f 2) (f 3) ≠ 0) :
    (traceArea f xs).2=(traceArea f ys).2 ↔ (census xs).inv=(census ys).inv := by
  rw [pairs f xs hx,pairs f ys hy]
  simp [model,ht,hu,mul_left_inj' nz]

def orders36 : List (List ℕ) :=
  [[2,2,3,3],[2,3,2,3],[2,3,3,2],[3,2,2,3],[3,2,3,2],[3,3,2,2]]

theorem counts36 :
    orders36.map (fun xs => (census xs).inv) = [0,1,2,2,3,4] ∧
    ∀ xs ∈ orders36, (census xs).twos=2 ∧ (census xs).threes=2 ∧
      ∀ i ∈ xs, i=2 ∨ i=3 := by decide +kernel

theorem one_bit36 (f : ℕ → Pt) (nz : det (f 2) (f 3) ≠ 0)
    (xs ys : List ℕ) (hx : xs ∈ orders36) (hy : ys ∈ orders36)
    (eq : (traceArea f xs).2 = (traceArea f ys).2)
    (bit : (xs.head? = some 2) ↔ (ys.head? = some 2)) : xs=ys := by
  obtain ⟨a,b,c⟩ := counts36.2 xs hx
  obtain ⟨d,e,g⟩ := counts36.2 ys hy
  have h := (same_inversions f xs ys c g (a.trans d.symm) (b.trans e.symm) nz).mp eq
  have key : ∀ u ∈ orders36, ∀ v ∈ orders36, (census u).inv=(census v).inv →
      ((u.head? = some 2) ↔ (v.head? = some 2)) → u=v := by decide +kernel
  exact key xs hx ys hy h bit

theorem nonparallel36 :
    0 < det (unit golden).1 (unit golden).2.1 ∧
    0 < det (vogel golden).1 (vogel golden).2.1 := by
  have hz := (ratio inside).1
  have hj : det (unit golden).1 (unit golden).2.1 = Real.sin golden := by
    simp only [unit,adjacent];ring_nf
  rw [hj]
  have key : det (vogel golden).1 (vogel golden).2.1 =
      Real.sqrt 2 * det (unit golden).1 (unit golden).2.1 := by
    simp [vogel,unit,det];ring
  rw [key,hj]
  exact ⟨hz, mul_pos (by positivity) hz⟩

end PrimeRibbon
