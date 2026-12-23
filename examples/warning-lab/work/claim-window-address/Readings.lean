import Stairs
namespace Window.Address
open Window.K Window.Warning

-- Read the shortest word that leads to the growing part of each law.
def out16 (d w : ℕ) := combine 16 4 3 8 0 d (restore 8 3 30 8 read16 8 w)
def out18 (d w : ℕ) := combine 18 4 0 9 6 d ((consult rowTable w).getD 0)
def out20 (d w : ℕ) := combine 20 4 1 7 5 d (restore 10 1 27 7 read20 7 w)

theorem run16 {n d : ℕ} (lo : 7≤d) (h : 2^d ∣ ways n 16) :
    out16 d (seen 8 30 8 n)=n%2^(d+4) := by
  rw [out16,read_more resolves16 reduce16 lo le_rfl h,
    combine_ok (by decide) (by decide : 0≤0+1) lift16 (by decide) h,
    show depth 3 8 4 d 0=d+4 by unfold depth;omega]

theorem run18 {n d : ℕ} (lo : 11≤d) (h : 2^d ∣ ways n 18) :
    out18 d (seen 9 11 8 n)=n%2^(d-2) := by
  rw [out18,nine (dvd_trans (Nat.pow_dvd_pow _ lo) h)]
  change combine 18 4 0 9 6 d (n%2^(0+9))=_
  rw [combine_ok (by decide) (by decide : 6≤5+1) lift18 (by decide) h,
    show depth 0 9 4 d 6=d-2 by unfold depth;omega]

theorem run20 {n d : ℕ} (lo : 6≤d) (h : 2^d ∣ ways n 20) :
    out20 d (seen 10 27 7 n)=n%2^(max 8 (d-1)) := by
  rw [out20,read_more resolves20 reduce20 lo le_rfl h,
    combine_ok (by decide) (by decide : 5≤4+1) lift20 (by decide) h,
    show depth 1 7 4 d 5=max 8 (d-1) by unfold depth;omega]

theorem first_jump (N : ℕ) :
    (∀ b, Decides 8 30 32 8 b N ↔ b≤36) ∧
    (∀ b, Decides 9 11 36 8 b N ↔ b≤34) ∧
    (∀ b, Decides 10 27 40 7 b N ↔ b≤39) :=
  ⟨fun _ => stairs16 (by decide) _ _ _,fun _ => stairs18 (by decide) _ _ _,
    fun _ => stairs20 (by decide) _ _ _⟩

theorem no_trade (N d : ℕ) :
    ¬Decides 8 30 d 7 2 N ∧ ¬Decides 9 11 d 7 8 N ∧ ¬Decides 10 27 d 6 1 N :=
  ⟨twin16' _ _,twin18at7 _ _,twin20 _ _⟩

end Window.Address
