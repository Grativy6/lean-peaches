import Prices

/- Translate the nine-bin names back to physical observations.
   The input alphabet can have 2 or 17 symbols, independently of the
   physical layout. Only the ending label is used to read the two sites. -/
namespace RecoveryBill
open BoxMass Prices
variable {k : Nat}

def addresses (a : Fin k) (B : Blocks.Layout 17 16) (w : List (Fin k)) :=
  (B.site (Arrival.since a w) 13,B.site (Events.changes a w) 13)

theorem extend {α β : Type} (u : List (Fin k) → α) (v : List (Fin k) → β)
    (m : Nat)
    (same : ∀ x y, List.length x=16 → List.length y=16 → v x=v y → u x=u y)
    (p : Catalog.lossless 16 m u) : Catalog.lossless 16 m v := by
  classical
  obtain ⟨send,read,h⟩ := p
  let replace := fun z =>
    if c : ∃ x, List.length x=16 ∧ v x=z then u (Classical.choose c) else u []
  refine ⟨send,fun z i => read (replace z) i,?_⟩
  intro w l
  have c : ∃ x, List.length x=16 ∧ v x=v w := ⟨w,l,rfl⟩
  obtain ⟨size,eq⟩ := Classical.choose_spec c
  have matchRow : replace (v w) = u w :=
    (dite_eq_left c).trans (same _ _ size l eq)
  simpa only [matchRow] using h w l

theorem cost (a : Fin k) {g top} (B : Blocks.Layout 17 16)
    (p : Binning.matchesAt B 13 g) (l : g≤1) (max : peak k g top) (m : Nat) :
    Catalog.lossless 16 m (addresses a B) ↔ top ≤ m := by
  have e : ∀ x y, List.length x=16 → List.length y=16 →
      (addresses a B x=addresses a B y ↔ view a g x=view a g y) := by
    intro x y s t
    have r := ClockPair.bounds a x
    have q := ClockPair.bounds a y
    rw [s] at r
    rw [t] at q
    have b := Binning.pair p r q
    simpa only [addresses,view,Prod.mk.injEq] using b
  rw [← Prices.check a l max]
  exact ⟨extend _ _ m (fun x y s t => (e x y s t).mpr),
    extend _ _ m (fun x y s t => (e x y s t).mp)⟩

theorem price {x b m} (p : 2^b < x) (q : x≤2^(b+1)) :
    x ≤ 2^m ↔ b+1≤m := by
  constructor
  · intro u
    apply Nat.le_of_not_gt
    intro v
    have h := Nat.pow_le_pow_right (n:=2) (by decide) (show m≤b by omega)
    omega
  exact fun h => Nat.le_trans q (Nat.pow_le_pow_right (by decide) h)

theorem binary (a : Fin 2) (m : Nat) :
    (Catalog.lossless 16 (2^m) (Restore.clocks a) ↔ 13≤m) ∧
    (Catalog.lossless 16 (2^m) (addresses a Binning.second) ↔ 14≤m) ∧
    (Catalog.lossless 16 (2^m) (addresses a Binning.first) ↔ 15≤m) := by
  refine ⟨Spare.thirteen a m,?_,?_⟩
  · rw [cost a _ Binning.second_13 (by decide) binary_first]
    exact price (b:=13) (by decide) (by decide)
  rw [cost a _ Binning.first_13 (by decide) binary_second]
  exact price (b:=14) (by decide) (by decide)

theorem seventeen (m : Nat) :
    (Catalog.lossless 16 (2^m) (Restore.clocks (13 : Fin 17)) ↔ 64≤m) ∧
    (Catalog.lossless 16 (2^m) (addresses (13 : Fin 17) Binning.second) ↔ 65≤m) ∧
    (Catalog.lossless 16 (2^m) (addresses (13 : Fin 17) Binning.first) ↔ 65≤m) := by
  refine ⟨Restore.sixty_four _ m,?_,?_⟩
  · rw [cost _ _ Binning.second_13 (by decide) many_first]
    exact price (b:=64) (by decide) (by decide)
  rw [cost _ _ Binning.first_13 (by decide) many_second]
  exact price (b:=64) (by decide) (by decide)

end RecoveryBill
