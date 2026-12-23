import Border

namespace Window.Narrow
open Window.K Window.Warning Window.Block

def stop (k : ℕ) := finalDepth k-k.log2
def slots (k : ℕ) := 2^(k.log2+1)
def oddRows (k : ℕ) := inside k (stop k) (slots k)
def book (k : ℕ) := closedLedger k (stop k) (slots k)

theorem slot_limits {k : ℕ} (lo : 3≤k) :
    k+1≤slots k ∧ slots k≤2*(k+1) := by
  have low := (Nat.le_log2 (by omega : k≠0)).mp (le_refl k.log2)
  exact ⟨Nat.lt_log2_self,by rw [slots,pow_succ];omega⟩

theorem timing {k : ℕ} (lo : 3≤k) :
    k.log2≤stop k ∧ stop k+1+(k.log2-1)=finalDepth k ∧
    2^stop k * slots k=2^(2*k-1) := by
  have one := (Nat.le_log2 (by omega : k≠0)).mpr (show 2^1≤k from by omega)
  have two := (Nat.le_log2 (by omega : k≠0)).mp (le_refl k.log2)
  have strict : k.log2<k := lt_of_not_ge fun h =>
    (Nat.lt_two_pow_self (n:=k)).not_ge ((Nat.pow_le_pow_right (by decide) h).trans two)
  rw [slots,←pow_add]
  unfold stop finalDepth
  exact ⟨by omega,by omega,by congr 1;omega⟩

theorem book_iff {k : ℕ} (lo : 3≤k) (n : ℕ) :
    n∈book k ↔ n∈ledger k (finalDepth k) ∧ n<2^(2*k-1) := by
  obtain ⟨fits,short⟩ := slot_limits lo
  obtain ⟨_,e,p⟩ := timing lo
  rw [book,clipped (by omega : 0<k) fits short _ (k.log2-1),e,p]

theorem all_inside {k : ℕ} (lo : 3≤k) (odd : Odd k) (n : ℕ) :
    n∈oddRows k ↔ Extra n k := by
  rw [oddRows,inside_iff (by omega : 0<k) (show 0<slots k from Nat.two_pow_pos _),(timing lo).2.2]
  exact and_iff_right_of_imp (band_bits n k lo odd)

theorem inside_price {k : ℕ} (lo : 3≤k) :
    (book k).Nodup ∧ (book k).length ≤ expense k (stop k) (slots k) ∧
      (book k).length ≤ 2*k^3-k+1 := by
  have hk : 0<k := by omega
  have dist : (book k).Nodup := in_once hk (slot_limits lo).2 _
  refine ⟨dist,budget hk (timing lo).1 _,?_⟩
  apply le_trans _ (cubic lo)
  rw [←List.toFinset_card_of_nodup dist,←List.toFinset_card_of_nodup (once hk _)]
  exact Finset.card_le_card (fun n mem => List.mem_toFinset.mpr
    (((book_iff lo n).mp (List.mem_toFinset.mp mem)).1))

theorem no_outside {k : ℕ} (lo : 3≤k) {f : ℕ → Tag} {g : ℕ → Bool}
    (agree : ∀ n<2^(2*k-1), sample k n=f n ∧ bell k n=g n) :
    sealedRead k (stop k) (slots k) f g=oddRows k := by
  apply closed_replay
  · exact fun n h => (agree n (((book_iff lo n).mp (List.mem_append_left _ h)).2)).1
  · exact fun n h => (agree n (((book_iff lo n).mp (List.mem_append_right _ h)).2)).2

theorem stop_seventeen :
    stop 17=28 ∧ slots 17=32 ∧ tagBits 17 28=11 ∧
    (book 17).length≤7870 ∧ (extras 17 28 32).length≤238 ∧
    ∀ n, n∈oddRows 17 ↔ Extra n 17 := by
  refine ⟨by decide,by decide,by decide,
    (inside_price (by decide : 3≤17)).2.1.trans (by decide +kernel),?_,
    all_inside (by decide) (by decide)⟩
  rw [extra_size]
  exact (Nat.mul_le_mul_left _ ((narrow (by decide : 0<17) 28).trans
    (min_le_left _ _))).trans (by decide)

end Window.Narrow
