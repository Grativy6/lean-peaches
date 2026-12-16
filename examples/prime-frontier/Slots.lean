import Size
import PrimeTable

/-! Relate the positions in the finite search to the primes that actually
divide each gcd. Repeated labels are harmless. -/
namespace PrimeWorkshop.Frontier.Mask

def atSlot (ps : List ℕ) (j : ℕ) := ps[j]?.getD 0
def takeSet (ps : List ℕ) (b : ℕ) := (Finset.range b).image (atSlot ps)

variable {ps : List ℕ} {m j n k data : ℕ} {s : Bag}

theorem slot_val (h : j < ps.length) : atSlot ps j = ps[j] := by
  simp [atSlot,h]

theorem all_slots (ps : List ℕ) : takeSet ps ps.length = ps.toFinset := by
  ext p
  rw [takeSet,Finset.mem_image,List.mem_toFinset,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,Finset.mem_range.mp hi,(slot_val (Finset.mem_range.mp hi)).symm⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨i,Finset.mem_range.mpr hi,slot_val hi⟩

theorem undo (sub : s ⊆ ps.toFinset) :
    ∃ t ⊆ Finset.range ps.length, t.image (atSlot ps) = s ∧ t.card ≤ s.card := by
  have rep (p : ℕ) : ∃ i, p ∈ s → i ∈ Finset.range ps.length ∧ atSlot ps i = p := by
    by_cases mem : p ∈ s
    · have h := sub mem
      rw [← all_slots,takeSet,Finset.mem_image] at h
      obtain ⟨i,hi,e⟩ := h
      exact ⟨i,fun _ => ⟨hi,e⟩⟩
    exact ⟨0,fun h => (mem h).elim⟩
  choose f hf using rep
  refine ⟨s.image f,?_,?_,Finset.card_image_le⟩
  · intro i hi
    obtain ⟨p,mem,rfl⟩ := Finset.mem_image.mp hi
    exact (hf _ mem).1
  ext p
  rw [Finset.image_image,Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [Function.comp_apply,(hf q hq).2]
    exact hq
  exact fun h => ⟨p,h,(hf p h).2⟩

theorem earlier (ys : List ℕ) (i : ℕ) (t : Bag) (low : m < j) :
    m ∈ finish j ys i t ↔ m ∈ t := by
  induction ys generalizing j with
  | nil => rfl
  | cons y ys ih =>
    simp only [finish]
    split <;> simp [low.ne,ih (by omega : m < j+1)]

theorem markedAt (ys : List ℕ) (j i : ℕ) (t : Bag) (h : m < ys.length) :
    j+m ∈ finish j ys i t ↔ ys[m].testBit i = true ∨ j+m ∈ t := by
  induction ys generalizing m j with
  | nil => simp at h
  | cons y ys ih =>
    cases m with
    | zero =>
      simp only [finish,add_zero,List.getElem_cons_zero]
      cases y.testBit i <;> simp [earlier ys i t (by omega : j < j+1)]
    | succ m =>
      have lo : m < ys.length := by simpa using h
      have ne : j+1+m ≠ j := by omega
      simp only [finish,List.getElem_cons_succ,show j+m.succ = j+1+m by omega]
      split <;> simp only [Finset.mem_insert,ne,false_or,ih _ lo]

theorem survived (small : n ≤ 820) (h : j < ps.length)
    (prime : Nat.Prime (atSlot ps j)) (I : List ℕ) :
    j ∉ dead (ps.map (marked n)) I ↔ atSlot ps j ∣ value n I := by
  induction I with
  | nil => simp [dead,value]
  | cons i I ih =>
    have mark := markedAt (ps.map (marked n)) 0 i (dead (ps.map (marked n)) I)
      (show j < (ps.map (marked n)).length by simpa)
    rw [zero_add,List.getElem_map,←slot_val h,marked_iff small prime] at mark
    change (¬ j ∈ dead (ps.map (marked n)) (i::I)) ↔ _
    rw [dead,show value n (i::I) = Nat.gcd (n.choose i) (value n I) from rfl,
      Nat.dvd_gcd_iff,←ih,mark]
    tauto

end PrimeWorkshop.Frontier.Mask
