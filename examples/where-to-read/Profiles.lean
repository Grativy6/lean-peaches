import SmallTable

/-! The exact trade between addresses used before the measurement and
tags kept after it for starting positions 1 through 23. -/
namespace PrimeWorkshop.Column
open Handle

def ordinaryPick (s : ℕ) :=
  if finiteNext s - 1 = 4 then 6 else finiteNext s - 1

def chooseColumn (m s : ℕ) :=
  if 1 ≤ m ∧ 7 ≤ s ∧ s ≤ 12 then 12
  else if 2 ≤ m ∧ 13 ≤ s ∧ s ≤ 18 then 18
  else if 3 ≤ m ∧ 19 ≤ s then 28
  else ordinaryPick s

def label (m i : ℕ) :=
  if 1 ≤ m ∧ i = 12 then 7
  else if 2 ≤ m ∧ i = 18 then 13
  else if 3 ≤ m ∧ i = 28 then 19
  else 0

def endpoint (t : ℕ) := if t = 7 then 12 else if t = 13 then 18 else 28
def decode (t : ℕ) := if t = 0 then exceptOne 5 else interpret t (endpoint t)
def sent (m : ℕ) := (positions 23).image (chooseColumn m)
def agenda (s i t : ℕ) :=
  if t = 0 then i = ordinaryPick s
  else t ≤ 19 ∧ t ≤ s ∧ s ≤ i ∧ i ≤ finiteLimit t ∧ i = endpoint t

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

theorem tables : ∀ m ∈ Finset.range 4,
    (sent m).card = 9-m ∧ ((sent m).image (label m)).card = m+1 ∧
    ∀ s ∈ positions 23, agenda s (chooseColumn m s) (label m (chooseColumn m s)) := by
  unfold agenda
  decide +kernel

theorem realizes {x : Case} {i t : ℕ} (cap : ask x ≤ 23) (clean : clear x)
    (valid : agenda (ask x) i t) : works (decode t) x i := by
  unfold agenda at valid
  by_cases zero : t = 0
  · rw [ite_eq_left zero] at valid
    have agree : ordinaryPick (ask x) = send (ask x) := by
      rw [ordinaryPick,send,last,small_next (by omega : ask x < 29)]
    rw [valid,agree,decode,ite_eq_left zero]
    exact gap_read x clean
  rw [ite_eq_right zero] at valid
  obtain ⟨small,start,early,bound,eq⟩ := valid
  rw [←small_limit small] at bound
  have h := (serve start early bound clean)
  unfold works decode
  rw [ite_eq_right zero,←eq]
  exact h

theorem attain {m : ℕ} (le : m ≤ 3) : tagged 23 (9-m) (m+1) := by
  obtain ⟨a,b,ok⟩ := tables m (Finset.mem_range.mpr (by omega))
  refine ⟨chooseColumn m,label m,decode,sent m,a.le,b.le,?_⟩
  intro x cap clean
  have mem := ask_mem cap
  exact ⟨Finset.mem_image_of_mem _ mem,realizes cap clean (ok _ mem)⟩

theorem exact_trade (b c : ℕ) : tagged 23 b c ↔ 6 ≤ b ∧ 1 ≤ c ∧ 10 ≤ b+c := by
  constructor
  · intro h
    have cost := tag_needed (by decide : 0 < 23) h
    rw [counts.2.2] at cost
    refine ⟨at23.mp (shows h),?_,cost⟩
    obtain ⟨f,t,d,L,_,small,ok⟩ := h
    have mem := (ok (tight 1 (by decide)) (by rw [tight_ask];decide)
      (tight_clear (by decide))).1
    exact (Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem t mem⟩).trans_le small
  rintro ⟨lo,pos,total⟩
  obtain ⟨f,t,d,L,addresses,kept,proof⟩ := attain (m:=9-b) (by omega)
  exact ⟨f,t,d,L,by omega,by omega,proof⟩

#print axioms exact_trade
end PrimeWorkshop.Column
