import TwoWidths

namespace SeparateCosts
open Window.K Window.Cover Window.Binary PriceKit Finset

theorem publicDigit (k b d y : ℕ) :
    (possible k (b+1) d y).card ≤ (possible k b d y).card := by
  have pos : 0<span k d := Nat.two_pow_pos _
  apply card_le_card
  intro r h
  unfold possible at *
  obtain ⟨n,N,E⟩ := (PriceKit.mem pos).mp h
  exact (PriceKit.mem pos).mpr ⟨n,N.of_dvd (Nat.pow_dvd_pow _ (Nat.le_succ b)),E⟩

theorem future (k b d y : ℕ) :
    (possible k b d y).card ≤ (possible k b (d+1) y).card ∧
    (possible k b (d+1) y).card ≤ 2*(possible k b d y).card := by
  let q := span k d
  have p : 0<q := Nat.two_pow_pos _
  have h : 0<span k (d+1) := Nat.two_pow_pos _
  unfold possible
  split_ands
  · refine le_trans (b := ((phases (Slice k b y) (span k (d+1))).image (fun i => i%q)).card)
      (card_le_card ?_) card_image_le
    intro r H
    obtain ⟨n,N,E⟩ := (PriceKit.mem p).mp H
    refine mem_image.mpr ⟨n%span k (d+1),(PriceKit.mem h).mpr ⟨n,N,rfl⟩,?_⟩
    exact (Nat.mod_mod_of_dvd n (show q∣span k (d+1) from
      Nat.pow_dvd_pow 2 (by omega : k.log2+d ≤ k.log2+(d+1)))).trans E
  · let s := phases (Slice k b y) q
    have sub : phases (Slice k b y) (span k (d+1)) ⊆ s ∪ s.image (fun x => q+x) := by
      intro r H
      obtain ⟨n,N,rfl⟩ := (PriceKit.mem h).mp H
      have a : n%q ∈ s := (PriceKit.mem p).mpr ⟨n,N,rfl⟩
      have l := Nat.mod_lt n h
      have e : n%span k (d+1)%q=n%q := Nat.mod_mod_of_dvd n (show q∣span k (d+1) from
        Nat.pow_dvd_pow 2 (by omega : k.log2+d ≤ k.log2+(d+1)))
      rw [TwoWidths.doubled] at l e ⊢
      change n%(q+q)<q+q at l
      by_cases small : n%(q+q)<q
      · rw [Nat.mod_eq_of_lt small] at e
        exact mem_union.mpr (Or.inl (e.symm ▸ a))
      · rw [Nat.mod_eq_sub_mod (show q≤n%(q+q) by omega),
            Nat.mod_eq_of_lt (show n%(q+q)-q<q by omega)] at e
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,a,show q+n%q=n%(q+q) by omega⟩))
    rw [two_mul]
    exact le_trans (card_le_card sub) (le_trans (card_union_le _ _)
      (Nat.add_le_add_left card_image_le _))

theorem price (k b d y c : ℕ) (p : 0<k) (pos : 0<d) :
    (cost k b d y c → cost k (b+1) d y c) ∧
    (cost k b (d+1) y c → cost k b d y c) ∧
    (cost k b d y c → cost k b (d+1) y (c+1)) := by
  cases d with
  | zero => omega
  | succ d =>
    have a := publicDigit k b (d+1) y
    have q := future k b (d+1) y
    simp only [cost_iff _ _ _ _ _ p,pow_succ]
    omega
end SeparateCosts
