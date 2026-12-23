import ByExponent
namespace Window.Amp
open Window.Warning Window.K

theorem monotone_price {k n m : ℕ} (hk : 0<k) (far : 3*k<n) (le : n≤m)
    (same : n ≡ m [MOD L k]) (q : ℕ) (h : Enough k n 0 q) :
    Enough k m 0 q := by
  have r := rhythm (by omega : k≤n) (by omega : k≤m) same
  rw [exact_price hk far,sizeUnit,mul_assoc] at h
  rw [exact_price hk (by omega),sizeUnit,mul_assoc (ratio _ _),←r]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (load_mono k le)))

theorem costs :
    needed 7 27=2 ∧ needed 16 52=1 ∧ needed 17 55=4 ∧ needed 42 137=5 ∧
    quotePrice 16 52 0=10 ∧ quotePrice 17 55 0=262 ∧
    (List.range 6).map (quotePrice 42 137)=[104720,104720,754,754,17,1] := by
  decide +kernel

theorem threshold16 : L 16*16 > load 16 3419 ∧ L 16*16≤load 16 3420 := by
  decide +kernel

theorem threshold17 : L 17*17 > load 17 14457 ∧ L 17*17≤load 17 14458 := by
  decide +kernel

theorem beyond_sixteen (n : ℕ) (h : 3136<n) :
    Extra n 16 ↔ Near 16 n (target 16 n) ∧ Left 16 n (target 16 n) := by
  have f := later_sixteen n h
  have z := enough_by (by decide) (by omega) f
  rw [useful (by decide : 0<16) (by omega : 3*16<n),Nat.eq_zero_of_le_zero z]
  refine ⟨fun t => ⟨t.1,t.2.1⟩,fun ⟨b,l⟩ => ⟨b,l,?_⟩⟩
  intro i
  have e : i.val=0 := by omega
  simpa only [e,Nat.add_zero,at_zero,Fin.val_zero,Nat.sub_zero,pow_zero] using l ⟨0,by omega⟩

theorem control_pair :
    address 3 5 11=23 ∧ trial 3 5 11=some 23 ∧
    address 2 7 12=90 ∧ trial 2 7 12=some 90 ∧
    address 7 13 20=26 ∧ trial 7 13 20=none ∧
    top 7 27 < 2^20 ∧ 2^20 < top 7 28 := by decide +kernel

theorem backward :
    position 7 565=6704088313500305334978617 ∧
    Bracket 7 (2^565) 6704088313500305334978617 ∧
    ¬Extra 6704088313500305334978617 7 := by
  rw [show Bracket 7 (2^565) 6704088313500305334978617 =
     (top 7 6704088313500305334978618 < 2^565 ∧ 2^565 < top 7 6704088313500305334978619) from rfl,
     ← correct]
  decide +kernel

theorem tiny_list : everyOdd 3=[7,23] ∧ everyOdd 5=[11] ∧ everyOdd 7=[15] := by
  decide +kernel

end Window.Amp
