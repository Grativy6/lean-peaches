import GapAudit
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {n b p u v m : ℕ}

def lastDial (n : ℕ) : ℕ :=
  if n%19≤16 then n%19 else if n%19=17 then 8 else 0

def reject (n : ℕ) : ℕ :=
  if n%17%2=lastDial n%2 then 0 else 1

def agree (n : ℕ) :=
  ∃ b : ℕ, ways n 16 ≡ 2^b [MOD 17] ∧ ways n 16 ≡ 2^b [MOD 19]

theorem read17 (n : ℕ) : ways n 16 ≡ 2^(n%17) [MOD 17] := by
  have h := reduce_row (by decide : Nat.Prime 17) (by decide : 16<17) n
  rwa [saturated _ _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<17)))] at h

theorem read19 (n : ℕ) : ways n 16 ≡ 2^lastDial n [MOD 19] := by
  have h := reduce_row (by decide : Nat.Prime 19) (by decide : 16<19) n
  apply h.trans
  rw [lastDial]
  split
  · next lo => rw [saturated _ _ lo]
  next gt =>
    have lt := Nat.mod_lt n (by decide : 0<19)
    split
    · next e => rw [e,←show (along 17 16).2=ways 17 16 by rw [along_exact]];decide +kernel
    rw [show n%19=18 by omega,←show (along 18 16).2=ways 18 16 by rw [along_exact]]
    decide +kernel

theorem read_pair (h : returnsAt p m)
    (ok : ∀ x y : Fin m, 2^x.val ≡ 2^y.val [MOD p] → x.val=y.val)
    (v : ways n 16 ≡ 2^u [MOD p]) (b : ℕ) :
    ways n 16 ≡ 2^b [MOD p] ↔ b%m=u%m := by
  have a := v.trans (fold_power h u)
  have z := fold_power h b
  constructor
  · intro y
    exact ok ⟨_,Nat.mod_lt _ h.1⟩ ⟨_,Nat.mod_lt _ h.1⟩
      (z.symm.trans (y.symm.trans a))
  intro e
  rw [e] at z
  exact a.trans z.symm

theorem answer17 (n b : ℕ) : ways n 16 ≡ 2^b [MOD 17] ↔ b%8=n%17%8 :=
  read_pair (m:=8) (by unfold returnsAt;decide) (by decide +kernel) (read17 n) b

theorem answer19 (n b : ℕ) : ways n 16 ≡ 2^b [MOD 19] ↔ b%18=lastDial n%18 :=
  read_pair (m:=18) (by unfold returnsAt;decide) (by decide +kernel) (read19 n) b

theorem two_dials (n : ℕ) : agree n ↔ reject n=0 := by
  rw [agree,reject]
  simp only [answer17,answer19]
  constructor
  · rintro ⟨b,a,c⟩
    rw [ite_eq_left (by omega : n%17%2=lastDial n%2)]
  intro accept
  split at accept
  · exact ⟨9*(n%17)+64*lastDial n,by omega,by omega⟩
  contradiction

theorem passes_both (hit : Extra n 16) : reject n=0 := by
  obtain ⟨_,b,power⟩ := (power_iff ..).mp hit
  apply (two_dials n).mp
  exact ⟨b,by rw [power],by rw [power]⟩

theorem agreement_is_not_a_hit : agree 36 ∧ ¬ Extra 36 16 := by
  rw [two_dials,band_iff 16 36 (by decide) (by decide)]
  decide

end Window.FactorGap
