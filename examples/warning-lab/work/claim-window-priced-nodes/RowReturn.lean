import MoreClocks
import ShortAndLong
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k a w i n x d p b : ℕ}

theorem Meter.read (H : Meter k a w s) (hi : i∈s)
    (here : x≡i [MOD 2^radius s i]) (next : n≡i [MOD 2^radius s i])
    (price : rent s i+p=b+w) :
    splitAtBit (ways x k) (ways n k) b ↔ splitAtBit x n p := by
  rw [splitAtBit,splitAtBit,H.count_bits hi here next price,
    H.count_bits hi here next (show rent s i+(p+1)=b+1+w by omega)]

theorem later_deep (H : Meter k a w s) (hit : Extra n k) (later : 2*k+1<n) :
    2^(2*k+1)∣ways n k := by
  have strict : ways (2*k+1) k<ways n k := by
    have p := H.positive
    have eq : ways (2*k+1+1) k=ways (2*k+1) k+ways (2*k+1) (k-1) := by
      cases k with
      | zero => contradiction
      | succ j => rfl
    have := ways_mono_runs k _ _ later
    rw [eq] at this
    exact (Nat.lt_add_of_pos_right (positive _ _)).trans_le this
  obtain ⟨_,e,E⟩ := (power_iff _ _).mp hit
  rw [(odd_half _).1,E] at strict
  rw [E]
  exact Nat.pow_dvd_pow 2 ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp strict)

theorem exact_return (H : Meter k a w s) (hi : i∈s)
    (here : 2*k+1≡i [MOD 2^radius s i]) (next : n≡i [MOD 2^radius s i])
    (price : rent s i+p=2*k+w)
    (hit : Extra n k) (later : 2*k+1<n) :
    HasDepth (n-(2*k+1)) p := by
  have deep := later_deep H hit later
  have low := halfway_divides _ _ hit
  have split : splitAtBit (ways (2*k+1) k) (ways n k) (2*k) := by
    rw [(odd_half _).1]
    refine ⟨(Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).trans
      (Nat.modEq_zero_iff_dvd.mpr low).symm,fun e => ?_⟩
    have d := Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr deep))
    exact Nat.not_succ_le_self _ ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp d)
  have v := (H.read hi here next price).mp split
  rwa [HasDepth,←Nat.modEq_iff_dvd' later.le,←Nat.modEq_iff_dvd' later.le]

theorem pegs {s : Finset ℕ} {i k p d a w : ℕ} (H : Meter k a w s)
    (fixed : i∈s ∧ radius s i=d ∧ rent s i+p=2*k+w ∧ 2*k+1≡i [MOD 2^d])
    (n : ℕ) (hit : Extra n k) (later : 2*k+1<n) (same : n≡2*k+1 [MOD 2^d]) :
    HasDepth (n-(2*k+1)) p := by
  obtain ⟨hi,r,c,x⟩ := fixed
  subst d
  exact exact_return H hi x (same.trans x) c hit later

theorem gap3 (n : ℕ) (hit : Extra n 3) (later : 7<n)
    (same : n≡7 [MOD 2^4]) : HasDepth (n-7) 4 :=
  pegs (i:=7) (d:=4) (p:=4) sheet3.meter (by decide +kernel) n hit later same

theorem gap16 (n : ℕ) (hit : Extra n 16) (later : 33<n)
    (same : n≡33 [MOD 2^4]) : HasDepth (n-33) 36 :=
  pegs (i:=1) (d:=4) (p:=36) sheet16.meter (by decide +kernel) n hit later same

theorem gap18 (n : ℕ) (hit : Extra n 18) (later : 37<n)
    (same : n≡37 [MOD 2^8]) : HasDepth (n-37) 34 :=
  pegs (i:=37) (d:=8) (p:=34) sheet18.meter (by decide +kernel) n hit later same

theorem gap20 (n : ℕ) (hit : Extra n 20) (later : 41<n)
    (same : n≡41 [MOD 2^6]) : HasDepth (n-41) 41 :=
  pegs (i:=41) (d:=6) (p:=41) sheet20.meter (by decide +kernel) n hit later same

theorem gap22 (n : ℕ) (hit : Extra n 22) (later : 45<n)
    (same : n≡45 [MOD 2^6]) : HasDepth (n-45) 43 :=
  pegs (i:=45) (d:=6) (p:=43) sheet22.meter (by decide +kernel) n hit later same

theorem gap42 (n : ℕ) (hit : Extra n 42) (later : 85<n)
    (same : n≡85 [MOD 2^7]) : HasDepth (n-85) 83 :=
  pegs (i:=85) (d:=7) (p:=83) sheet42.meter (by decide +kernel) n hit later same

theorem real_return : HasDepth (23-7) 4 :=
  gap3 23 ((three_iff _).mpr (.inr rfl)) (by decide) (by decide)

end Window.Addresses
