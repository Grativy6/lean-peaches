import ReaderRange
namespace DivisorDesk
open Window.Exponents Window.Hundred Window.K

def same (x y h : ℕ) := ∀ d, d≤h → (d∣x ↔ d∣y)
def sample := Nat.lcmUpto 16 + 32

theorem last_tie : same 16 sample 106 ∧ ¬(107∣16 ↔ 107∣sample) := by
  rw [sample,sixteen_period]
  have by107 : ∀ d ∈ Finset.range 107, d∣16 ↔ d∣720720+32 := by decide +kernel
  exact ⟨fun d h => by107 d (Finset.mem_range.mpr (by omega)),by decide⟩

theorem trouble : Observed 16 (Nat.lcmUpto 16) 16 ∧ Observed 16 (Nat.lcmUpto 16) sample ∧
    16%Nat.lcmUpto 16=16 ∧ sample%Nat.lcmUpto 16=32 ∧
    Window.Hundred.answer 16 six=16 ∧ Window.Hundred.answer sample six=16 := by
  have X : 16%Nat.lcmUpto 16=16 := by rw [sixteen_period]
  have Y : sample%Nat.lcmUpto 16=32 := by rw [sample,sixteen_period]
  have K : Window.Hundred.answer 16 six = 16 := by decide
  refine ⟨visible (by rw [X];exact .inl le_rfl),visible (by rw [Y];exact .inr rfl),X,Y,K,?_⟩
  have bound : cap six ≤ 106 := by decide
  exact (same_path six (b:=16) (c:=sample)
    (fun d hd => last_tie.1 d ((within 16 six d hd).trans bound))).symm.trans K

theorem fake : Window.Hundred.answer 17 six=1 ∧ ¬ Observed 16 ceiling 17 := by
  refine ⟨by decide,?_⟩
  intro h
  have := proved 17 h
  rw [Nat.mod_eq_of_lt (by decide : 17 < ceiling)] at this
  unfold original at this;omega

theorem table16 : Tight (Nat.lcmUpto 16) := sixteen_period.symm ▸ anchor
theorem table32 : Tight (Nat.lcmUpto 32) := full

theorem old_at {m : ℕ} (h : Tight m) (big : 32 < m) (r : ℕ) :
    (∃ n b : ℕ, (∑ j ∈ Finset.range 17, n.choose j) = 2^b ∧ b%m=r) ↔ original r := by
  simpa only [Window.Center.standard_count] using exact_residues (r:=r) h big

theorem five_fails (T : Quiz) (ok : valid ceiling T) : 6 ≤ depth T :=
  adaptive_price.2 ⟨T,ok,rfl⟩

theorem list_lower (L : List ℕ) (ok : works ceiling L) : 11 ≤ L.length :=
  (fixed_price.2 (show L.toFinset.card ∈ {z | ∃ S, Fixed ceiling S ∧ S.card=z}
    from ⟨_,(as_set _ _).mp ok,rfl⟩)).trans L.toFinset_card_le

end DivisorDesk
