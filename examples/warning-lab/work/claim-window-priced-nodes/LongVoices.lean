import IntegerModels
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k v b w : ℕ} {xs : List ℕ}

theorem pair_le_rent {i j : ℕ} (hj : j∈s.erase i) : common i j≤rent s i :=
  Finset.single_le_sum (f:=common i) (fun _ _ => Nat.zero_le _) hj

theorem price_limit (h : Pack k b v xs) (i : ℕ) (hi : i∈xs.toFinset) :
    rent xs.toFinset i≤v :=
  (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp ((cast_dvd _ ((2:ℕ)^v)).mp
    (by push_cast; exact dvd_trans (rent_exact xs.toFinset i).1 (h.read hi).2))

theorem lift_record (h : Pack k b v xs) (fact : HasDepth k.factorial w)
    (ample : 2*v < b+w) :
    Record (reports k) xs.toFinset (radius xs.toFinset) := by
  refine ⟨(reports_monic k).1,(reports_monic k).2.trans
    (h.1.symm.trans (List.toFinset_card_of_nodup h.2.1).symm),?_,fun _ _ => le_rfl⟩
  intro i hi
  have div := (h.read hi).1
  have cost := price_limit h i hi
  have reach : radius xs.toFinset i ≤ rent xs.toFinset i+1 :=
    Finset.sup_le fun _ a => Nat.succ_le_succ (pair_le_rent a)
  exact dvd_trans (pow_dvd_pow _ (by omega : rent xs.toFinset i+radius xs.toFinset i ≤ b+w))
    (scaled_value fact.1 rfl div)

theorem wide_cover (h : Pack k b v xs) (fact : HasDepth k.factorial w)
    (pos : 0<k) (room : 2*v≤b+w) (n : ℕ) :
    2^b∣ways n k ↔ Observed xs.toFinset (lengths xs.toFinset (b+w)) n := by
  have sz := (List.toFinset_card_of_nodup h.2.1).trans h.1
  have nonempty : xs.toFinset.Nonempty := card_pos.mp (by omega)
  have c : Room xs.toFinset (b+w) := by
    intro i hi j hj
    have := price_limit h i hi
    have := pair_le_rent hj
    omega
  rw [←(genuine k).level fact n b]
  exact low_iff (reports_monic k).1 ((reports_monic k).2.trans sz.symm)
    nonempty (fun _ hi => scaled_value fact.1 rfl (h.read hi).1) c n

theorem separate_wide (h : Pack k b v xs) (_fact : HasDepth k.factorial w)
    (room : 2*v<b+w) :
    Separated xs.toFinset (lengths xs.toFinset (b+w)) := by
  intro i hi
  apply Finset.sup_le
  intro j hj
  have := price_limit h i hi
  have := pair_le_rent hj
  unfold lengths;omega

theorem wide_unique (h : Pack k b v xs) (fact : HasDepth k.factorial w)
    (pos : 0<k) (room : 2*v<b+w) (n : ℕ) :
    2^b∣ways n k ↔ ∃! i, i∈xs.toFinset ∧ n≡i [MOD 2^lengths xs.toFinset (b+w) i] := by
  have sep := separate_wide h fact room
  rw [wide_cover h fact pos room.le]
  constructor
  · rintro ⟨i,hi,nx⟩
    exact ⟨i,⟨hi,nx⟩,fun j h => no_shared h.1 hi (sep _ h.1) (sep _ hi) h.2 nx⟩
  · rintro ⟨i,⟨hi,hit⟩,_⟩;exact ⟨i,hi,hit⟩

theorem all_137 (n : ℕ) :
    2^274∣ways n 137 ↔
      ∃! i, i∈proposed.toFinset ∧ n≡i [MOD 2^(408-rent proposed.toFinset i)] :=
  wide_unique checked factorial_bits (by decide) (by decide) n

end Window.Addresses
