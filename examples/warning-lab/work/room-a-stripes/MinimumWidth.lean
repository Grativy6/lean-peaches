import CompleteFamilies

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open scoped Classical

/-- Fix the parity. Ask for all depths at a single ordinary address. -/
def faithful (A r e : ℕ) :=
  ∀ k l, k%2=r → l%2=r → k%2^e=l%2^e →
    ∀ q, A < 2^q → loss (cleared k) A q=loss (cleared l) A q

def needed (C D W : ℕ) (β : ℤ) :=
  if 2*(D:ℤ)+β=C then W+2 else W

theorem first_diff (x j : ℕ) :
    (x+2^j)%2^j=x%2^j ∧ (x+2^j)%2^(j+1)≠x%2^(j+1) := by
  refine ⟨Nat.add_mod_right _ _,fun eq => ?_⟩
  have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right x (2^j))).mp
    (show x ≡ x+2^j [MOD 2^(j+1)] from eq.symm)
  rw [Nat.add_sub_cancel_left] at dv
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp dv
  omega

theorem Row.suffices (p : Prefix A a n) (bit : r < 2)
    (row : Row A (start a r) (rate a r) x C D W)
    (le : needed C D W (rate a r) ≤ e) : faithful A r e := by
  intro k l parity other same q lo
  have full : W ≤ e := by unfold needed at le;split at le <;> omega
  rw [row.complete p bit parity lo,row.complete p bit other lo]
  apply if_congr _ rfl rfl
  unfold predicts
  split
  · rename_i little
    have cap : 18 ≤ e := by have := row.toChoice.prices;omega
    have short := Deep.trim cap same
    unfold early
    have min : 8 ≤ q := by
      by_contra! bad
      have := p.limits
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q ≤ 7)
      omega
    have read (j : ℕ) (dv : j ∣ 2^18) : k%j=l%j := Nat.ModEq.of_dvd dv
      (show k ≡ l [MOD 2^18] from short)
    interval_cases q <;> simp [earlyTest,read 512 (by decide),read 1024 (by decide),
      read 2048 (by decide),read 4096 (by decide),read 8192 (by decide),
      read 32768 (by decide),read 131072 (by decide),read 262144 (by decide)]
  rw [Deep.trim full same]
  unfold sent
  by_cases exact : 2*(D:ℤ)+rate a r=C
  · rw [needed,ite_eq_left exact] at le
    rw [Deep.trim le same]
  simp [exact]

theorem Row.minimum (p : Prefix A a n) (bit : r < 2)
    (row : Row A (start a r) (rate a r) x C D W) :
    faithful A r e ↔ needed C D W (rate a r) ≤ e := by
  refine ⟨fun good => ?_,row.suffices p bit⟩
  have info := p.info bit
  have parity := (parity_of_mod (by decide : 1 ≤ 19)
    (row.same.trans (Nat.mod_eq_of_lt info.2.1).symm)).trans info.2.2.1
  have price := row.toChoice.prices
  have lo := row.toChoice.hit.1
  by_contra! short
  unfold needed at short
  split at short
  · rename_i exact
    obtain ⟨same,apart⟩ := first_diff x (W+1)
    have word := Deep.trim (Nat.le_succ W) same
    have high := (parity_of_mod (by omega) same).trans parity
    have eq := good _ _ high parity (Deep.trim (by omega : e ≤ W+1) same) _ lo
    have first : sent x C D W x (rate a r) := ⟨exact,Nat.mod_eq_of_lt row.short⟩
    have miss : ¬sent x C D W (x+2^(W+1)) (rate a r) :=
      fun q => apart (q.2.trans first.2.symm)
    rw [(row.rule word).1,ite_eq_right miss,(row.rule (k:=x) rfl).1,ite_eq_left first] at eq
    contradiction
  rename_i strict
  obtain ⟨same,apart⟩ := first_diff x (W-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ W)] at apart
  have high := (parity_of_mod (by omega) same).trans parity
  have eq := good _ _ high parity (Deep.trim (by omega : e ≤ W-1) same) _ lo
  have miss : ¬sent x C D W x (rate a r) := fun h => strict h.1
  rw [row.all p bit high price.1 lo,ite_eq_right (by tauto),
    (row.rule (k:=x) rfl).1,ite_eq_right miss] at eq
  contradiction

end Stripes.Lifted
