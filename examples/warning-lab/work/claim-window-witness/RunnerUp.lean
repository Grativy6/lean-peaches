import FourFlags

namespace Window.Witness
open Window.Samples Window.K Window.Warning Window.Block
set_option exponentiation.threshold 1200000

def WinnerAt (i u : ℕ) :=
  early (prefixAt i u) ∧ (prefixAt i u).log2=u ∧
    2^(u+18) ∣ ways (prefixAt i u) 16

theorem flagged {i u : ℕ} (flag : (record21 i).testBit u=true) : WinnerAt i u := by
  have lim : i<16 ∧ 4≤u+1 ∧ u≤642368 := by rw [record21_iff] at flag;omega
  have h := flag
  rw [←(checked i lim.1).1,alert_iff] at h
  have marked : (prefixAt i u).testBit u=true := by
    rw [prefixAt,Nat.testBit_mod_two_pow,h.2.1,decide_eq_true (by omega : u<u+1)]
    rfl
  have small : prefixAt i u < 2^(u+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have low : 2^u ≤ prefixAt i u := le_of_not_gt (fun x =>
    by rw [Nat.testBit_lt_two_pow x] at marked;contradiction)
  have pos := (Nat.two_pow_pos _).trans_le low
  have size : (prefixAt i u).log2=u := by
    have l := (Nat.le_log2 pos.ne').mpr low
    have r := (Nat.log2_lt pos.ne').mpr small
    omega
  have hi : early (prefixAt i u) :=
    small.trans_le (Nat.pow_le_pow_right (by decide) (by omega : u+1≤1048572))
  have same : prefixAt i u % 16=i := by
    have q := (climb_ok 4 i 19 lim.1).1
    rw [prefixAt,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 lim.2.1)]
    exact q
  refine ⟨hi,size,?_⟩
  apply (run_iff (m:=4) (j:=19) (d:=u+18) (L:=21) pos.ne'
    (by change u+18≤1048574;omega) (by omega)).mpr
  change (alert (root16 (prefixAt i u %16)) visibleBits 21).testBit (prefixAt i u).log2=true ∧
    prefixAt (prefixAt i u %16) (prefixAt i u).log2=prefixAt i u
  rw [size,same,(checked _ lim.1).1]
  exact ⟨flag,rfl⟩

def second (n : ℕ) := n=prefixAt 0 317810 ∨ n=prefixAt 6 642368 ∨ n=prefixAt 9 179515

theorem winners (n : ℕ) (hi : early n) :
    2^(n.log2+18) ∣ ways n 16 ↔ n=33 ∨ second n := by
  constructor
  · intro h
    by_cases z : n=0
    · subst n
      exact ((by decide +kernel : ¬ 2^((0:ℕ).log2+18) ∣ ways 0 16) h).elim
    obtain ⟨flag,p⟩ := mark21 z hi h
    rw [record21_iff] at flag
    unfold second
    rcases flag with ⟨i,u⟩|⟨i,u⟩|⟨i,u⟩|⟨i,u⟩
    · rw [i,u] at p
      exact .inr (.inl p.symm)
    · rw [i,u,at33] at p
      exact .inl p.symm
    · rw [i,u] at p
      exact .inr (.inr (.inl p.symm))
    · rw [i,u] at p
      exact .inr (.inr (.inr p.symm))
  · have yes (i u : ℕ) (h : (record21 i).testBit u=true) :
        2^((prefixAt i u).log2+18) ∣ ways (prefixAt i u) 16 := by
      rw [(flagged h).2.1]
      exact (flagged h).2.2
    rintro (rfl|rfl|rfl|rfl)
    · rw [(odd_half 16).1];decide +kernel
    · exact yes _ _ ((record21_iff _ _).mpr (.inl ⟨rfl,rfl⟩))
    · exact yes _ _ ((record21_iff _ _).mpr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
    · exact yes _ _ ((record21_iff _ _).mpr (.inr (.inr (.inr ⟨rfl,rfl⟩))))

theorem three_lengths (n : ℕ) (h : second n) :
    early n ∧ (n.log2=317810 ∨ n.log2=642368 ∨ n.log2=179515) := by
  have get (i u : ℕ) (ok : (record21 i).testBit u=true) :=
    And.intro (flagged ok).1 (flagged ok).2.1
  rcases h with rfl|rfl|rfl
  · have a := get 0 317810 (by rw [record21_iff];omega)
    exact ⟨a.1,Or.inl a.2⟩
  · have a := get 6 642368 (by rw [record21_iff];omega)
    exact ⟨a.1,Or.inr (Or.inl a.2)⟩
  · have a := get 9 179515 (by rw [record21_iff];omega)
    exact ⟨a.1,Or.inr (Or.inr a.2)⟩

theorem three_depths (n : ℕ) (h : second n) :
    (ways n 16).trailingZeros=n.log2+18 ∧ ¬Extra n 16 := by
  obtain ⟨hi,wide⟩ := three_lengths n h
  have ne : n≠33 := by
    intro e
    have u : n.log2=5 := by rw [e];decide
    omega
  exact ⟨trailing_of_depth ⟨(winners n hi).mpr (.inr h),mt (top n hi).mp ne⟩,
    mt (million_bits _ hi).mp ne⟩

end Window.Witness
