import Necessary
import AnyRequest

/-! Ask about a whole collection of budgets using exactly the same
notion of minimum as in the flat-price theorem. -/
namespace PrimeWorkshop.Frontier

variable {n k : ℕ} {D : Roster}

def together (n : ℕ) (W : ℕ → Prop) :=
  ∃ R : ℕ → Roster, Monotone R ∧ (∀ k, serves n k (R k)) ∧ ∀ k, W k → best n k (R k)

theorem recast (n k : ℕ) (D : Roster) : serves n k D ↔ Growth.serves n k D := by
  simp only [serves,valid,inside,value,Growth.serves,Growth.legal,Growth.meaning]

theorem cost_eq (lo : 2 ≤ n) (opt : best n k D) : D.card = price n k := by
  obtain ⟨E,b,e⟩ := optimum lo k
  exact (le_antisymm (opt.2 _ b.1) (b.2 _ opt.1)).trans e

theorem use_table (lo : 2 ≤ n) (schedule : ℕ → ℕ)
    (exact_price : ∀ k m, (∃ B : Roster, Growth.serves n k B ∧ B.card ≤ m) ↔ schedule k ≤ m)
    (k : ℕ) : price n k = schedule k := by
  obtain ⟨D,d,eq⟩ := optimum lo k
  obtain ⟨E,ok,cap⟩ := (exact_price k (schedule k)).mpr le_rfl
  exact le_antisymm (eq.ge.trans ((d.2 _ ((recast ..).mpr ok)).trans cap))
    ((exact_price _ _).mp ⟨D,(recast ..).mp d.1,eq.le⟩)

theorem prices118 : price 118 3 = 6 ∧ price 118 4 = 6 := by
  have f := (FlatExample.earlier FlatExample.finalList).mpr (by decide +kernel)
  exact ⟨(cost_eq (by decide) f).symm.trans FlatExample.still_six.2,
    (cost_eq (by decide) FlatExample.still_six.1).symm.trans FlatExample.still_six.2⟩

theorem prices1211 (k : ℕ) : price 1211 k = Pairing.price k :=
  use_table (by decide) _ Pairing.exact_price k

theorem prices1274 (k : ℕ) : price 1274 k = Second.price k :=
  use_table (by decide) _ Second.exact_price k

theorem exact_at (lo : 2 ≤ n) (ok : serves n k D) :
    best n k D ↔ D.card = price n k := by
  refine ⟨cost_eq lo,fun eq => ⟨ok,?_⟩⟩
  obtain ⟨E,h,he⟩ := optimum lo k
  exact fun _ hF => (eq.trans he.symm).le.trans (h.2 _ hF)

theorem compare_plans (n : ℕ) (lo : 2 ≤ n) (W : ℕ → Prop) :
    together n W ↔ ∃ R : ℕ → Roster, (Monotone R ∧ ∀ k, Growth.serves n k (R k)) ∧
      ∀ k, W k → (R k).card = price n k := by
  constructor
  · rintro ⟨R,mono,ok,good⟩
    exact ⟨R,⟨mono,fun j => (recast ..).mp (ok j)⟩,fun k hk => cost_eq lo (good k hk)⟩
  rintro ⟨R,⟨mono,ok⟩,good⟩
  have h (j : ℕ) := (recast ..).mpr (ok j)
  exact ⟨R,mono,h,fun k hk => (exact_at lo (h _)).mpr (good k hk)⟩

theorem row1211 (W : ℕ → Prop) :
    together 1211 W ↔ ¬(W 2 ∧ W 3 ∧ W 4) := by
  rw [compare_plans _ (by decide),←Pairing.first_row]
  simp only [prices1211,Pairing.can,Pairing.good,Pairing.exactAt]

theorem row1274 (W : ℕ → Prop) :
    together 1274 W ↔ ¬(W 2 ∧ W 4) ∧ ¬(W 3 ∧ W 4) ∧ ¬(W 3 ∧ W 5) := by
  rw [compare_plans _ (by decide),←Pairing.second_row]
  simp only [prices1274,Pairing.other,Second.growing]

/-- The prices through six do not decide whether budgets two and four
can both be served at minimum cost without ever withdrawing a label. -/
theorem same_prices :
    (∀ k ≤ 6, price 1211 k = price 1274 k) ∧
    together 1211 (fun k => k = 2 ∨ k = 4) ∧
    ¬together 1274 (fun k => k = 2 ∨ k = 4) := by
  refine ⟨fun k le => ?_,(row1211 _).mpr (by decide),mt (row1274 _).mp (by decide)⟩
  rw [prices1211,prices1274,Pairing.equal_tables k le]

#print axioms same_prices

end PrimeWorkshop.Frontier
