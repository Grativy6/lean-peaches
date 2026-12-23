import EveryThreshold
import EvenRounds

namespace Window.FixedPair
open TheSameDraw DrawBatches Window.PrimeBand Window.Warning

def ask (n j : ℕ) := pick (onRow n) j

theorem what_tested (n j : ℕ) :
    ask n j=true ↔ Tied (j+1) (atRow count16 n) (atRow fit16 n) := by
  rw [exact_depth (Nat.succ_pos _),ask,pick,decide_eq_true_eq]
  rfl

-- The input row is hidden. Only the tie/no-tie replies are observed.
def pool (N low n : ℕ) := low<n ∧ ¬Extra n 16 ∧ onRow n≤N

def checksRow (N low ref : ℕ) (mark : ℕ → Prop) : Prop :=
  ∀ n, pool N low n → (∀ j, j < N → mark j → ask n j=pick ref j) → onRow n=ref

theorem reference (N low ref : ℕ) (mark : ℕ → Prop) :
    checksRow N low ref mark ↔ Checks N ref mark := by
  constructor
  · intro certify q small eq
    obtain ⟨n,late,miss,e⟩ := every_threshold q low
    rw [←e]
    apply certify n ⟨late,miss,e.trans_le small⟩
    intro j valid test
    rw [ask,e]
    exact (eq j valid test).symm
  · intro good n h same
    exact good _ h.2.2 (fun j valid test => (same j valid test).symm)

theorem boundary {N low ref : ℕ} (valid : ref≤N) (mark : ℕ → Prop) :
    checksRow N low ref mark ↔ (0<ref → mark (ref-1)) ∧ (ref < N → mark ref) := by
  rw [reference,boundary_iff valid]

theorem in_advance (N low : ℕ) (mark : ℕ → Prop) :
    (∀ r, r≤N → checksRow N low r mark) ↔ ∀ j, j < N → mark j := by
  simp only [reference]
  exact universal_iff N mark

def solvesRows (N : ℕ) : List ℕ → (ℕ → Prop) → Prop
  | [], live => ∀ n r, live n → live r → onRow n = onRow r
  | b::bs, live =>
    ∃ ds : List ℕ, ds.length≤b ∧ (∀ i∈ds, i < N) ∧
      ∀ n, live n → solvesRows N bs (fun r => live r ∧ ds.map (ask r)=ds.map (ask n))

-- Quotienting histories by their meanings is lossless for this instrument.
theorem transfer (N : ℕ) (bs : List ℕ) {live levels : ℕ → Prop}
    (exactImage : ∀ p, levels p ↔ ∃ n, live n ∧ onRow n=p) :
    solvesRows N bs live ↔ Solves N bs levels := by
  induction bs generalizing live levels with
  | nil =>
    rw [solvesRows,Solves]
    constructor
    · intro rows p q a b
      obtain ⟨n,m,rfl⟩ := (exactImage p).mp a
      obtain ⟨r,f,rfl⟩ := (exactImage q).mp b
      exact rows n r m f
    · intro ok n r a b
      exact ok _ _ ((exactImage _).mpr ⟨n,a,rfl⟩) ((exactImage _).mpr ⟨r,b,rfl⟩)
  | cons b bs ih =>
    rw [solvesRows,Solves]
    have sub (ds : List ℕ) (n p : ℕ) :
        (levels p ∧ output ds p=output ds (onRow n)) ↔
        ∃ r, (live r ∧ ds.map (ask r)=ds.map (ask n)) ∧ onRow r=p := by
      rw [exactImage]
      constructor
      · rintro ⟨⟨r,h,rfl⟩,eq⟩
        exact ⟨r,⟨h,eq⟩,rfl⟩
      · rintro ⟨r,⟨h,eq⟩,rfl⟩
        exact ⟨⟨_,h,rfl⟩,eq⟩
    constructor
    · rintro ⟨ds,size,legal,next⟩
      refine ⟨ds,size,legal,?_⟩
      intro p h
      obtain ⟨n,l,rfl⟩ := (exactImage _).mp h
      exact (ih (sub ds n)).mp (next _ l)
    · rintro ⟨ds,size,legal,next⟩
      refine ⟨ds,size,legal,fun n h => (ih (sub ds n)).mpr ?_⟩
      exact next _ ((exactImage _).mpr ⟨_,h,rfl⟩)

theorem row_schedules (N low : ℕ) (bs : List ℕ) :
    solvesRows N bs (pool N low) ↔ N+1≤capacity bs := by
  rw [←capacity_iff]
  apply transfer
  intro p
  constructor
  · intro h
    obtain ⟨n,late,miss,e⟩ := every_threshold p low
    exact ⟨n,⟨late,miss,e.trans_le h⟩,e⟩
  · rintro ⟨n,h,rfl⟩
    exact h.2.2

theorem row_game {N low n : ℕ} (h : pool N low n)
    (bs : List ℕ) (enough : N+1≤capacity bs) :
    play N (ask n) 0 bs=onRow n := recovers h.2.2 bs enough

theorem sixty_test (low : ℕ) (mark : ℕ → Prop) :
    checksRow 100 low 60 mark ↔ mark 59 ∧ mark 60 := by
  rw [reference]
  exact sixty mark

end Window.FixedPair
