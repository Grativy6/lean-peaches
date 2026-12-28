import BothSigns

/- Discharge the short, explicitly visible statements read by the
   other proof. These certificates use the actual 23-round integer. -/
namespace SignedReceipt
open BothSigns

theorem complete : guards ∧ priorReport ∧ finalReport := by
  obtain ⟨_,fresh,_,old⟩ := Ends.recorded
  exact ⟨Surplus.final_bits,⟨old,Ends.old_ends⟩,fresh⟩

theorem at_all_widths :
    onCounts (fun count => allI (fun m => allI (fun y =>
      implies (leI 28 m) (implies (leI m 12582825) (implies (mirror m y) (full count m y)))))) :=
  longer_law complete.1 complete.2.2

theorem limits : ∀ m : ℕ, 64 ≤ m →
    (fitsEarlier m ↔ m ≤ 12582816) ∧ (fitsSomeDepth m ↔ m ≤ 12582825) := by
  intro m lo
  exact ⟨former_law complete.2.1 m lo,last_law complete.1 complete.2.2 m lo⟩

theorem price : ∀ m b : ℕ, 12000000 ≤ m →
    (works m b ↔ 64 ≤ b ∧ m ≤ 12582825) :=
  price_law complete.2.2

end SignedReceipt
