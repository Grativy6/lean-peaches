import JoinedBands

namespace ReturnRoad
open PrimeWorkshop.Handle PrimeWorkshop.Column TwoMore

-- For a requested budget, join the first j pairs after start 6.
-- The untouched suffix uses individual hit bands, at zero extra tag cost.
def rest (N j : ℕ) := Nat.primesLE N \ Nat.primesLE (start j - 1)

theorem remaining (N j : ℕ) :
    (rest N j).card = Nat.primeCounting N - (3+2*j) := by
  unfold rest
  rcases le_total (start j-1) N with le|le
  · rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono le),
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting,counted]
  · have h := Nat.monotone_primeCounting le
    rw [counted] at h
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono le),
      Finset.card_empty,Nat.sub_eq_zero_of_le h]

theorem later {N j s : ℕ} (a : start j ≤ s) (cap : s≤N) :
    send s ∈ (rest N j).image last := by
  have hi := (starts_prime j).1
  have pa : start j ∈ starts s :=
    Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨a,(starts_prime j).2⟩)
  have le : start j ≤ anchor s := Finset.le_max' _ _ pa
  have mem : anchor s ∈ starts s := Finset.max'_mem _ _
  obtain ⟨b,p⟩ := Nat.mem_primesLE.mp ((Finset.mem_insert.mp mem).resolve_left (by omega))
  refine Finset.mem_image.mpr ⟨anchor s,Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr
    ⟨b.trans cap,p⟩,?_⟩,?_⟩
  · rw [Nat.mem_primesLE]; omega
  · have lt : s < nxt s := (after _).1
    have ne : last s ≠ 4 := by change nxt s-1≠4;omega
    rw [send,ite_eq_right ne,last,last,anchor_next (by omega)]

theorem feasible {N b c j : ℕ} (sites : 3+j+(Nat.primeCounting N-(3+2*j)) ≤ b)
    (tags : 1+j ≤ c) : tagged N b c := by
  obtain ⟨f,t,L,size,mass,_,zeroTag,ok⟩ := joined j
  let M := (rest N j).image last
  refine ⟨fun s => if s < start j then f s else send s,t,readAt,L∪M,?_,?_,?_⟩
  · apply (Finset.card_union_le ..).trans
    have u : M.card ≤ (rest N j).card := Finset.card_image_le
    rw [remaining] at u
    omega
  · have sub : (L∪M).image t ⊆ insert 0 (L.image t) := by
      intro v h
      obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp h
      rcases Finset.mem_union.mp mem with low|high
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem t low)
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp high
      obtain ⟨x,y⟩ := Finset.mem_sdiff.mp hp
      have pr := (Nat.mem_primesLE.mp x).2
      have le : start j ≤ p := by
        by_contra! lt
        exact y (Nat.mem_primesLE.mpr ⟨by omega,pr⟩)
      have a := (after p).1
      exact Finset.mem_insert.mpr (.inl (zeroTag _ (by unfold last;omega)))
    exact (Finset.card_le_card sub).trans (mass.trans tags)
  intro x bound pre
  by_cases test : ask x < start j
  · obtain ⟨a,e⟩ := ok x test pre
    exact ⟨by simp [test,a],by simpa only [ite_eq_left test] using e⟩
  · have low := not_lt.mp test
    have mem := later low bound
    have s : start j ≤ send (ask x) := by
      have a := (after (ask x)).1
      have h := (starts_prime j).1
      unfold send last;split <;> omega
    refine ⟨by simp [test,M,mem],?_⟩
    simpa [good,works,test,zeroTag _ s,readAt] using gap_read x pre

def lower (N : ℕ) :=
  if N≤1 then N else if N≤3 then 2 else 2+Nat.primeCounting N/2

theorem small {N b c : ℕ} (h : N≤3) (lo : lower N ≤ b)
    (price : 0<N → 1≤c) : tagged N b c := by
  by_cases zero : N=0
  · refine ⟨id,id,fun _ => id,∅,by simp,by simp,?_⟩
    intro x hx _
    have := (query_first x).1.1
    omega
  have one := price (by omega)
  let L : Finset ℕ := if N=1 then {1} else {1,3}
  refine ⟨greedy,fun _ => 0,fun _ => exceptOne 3,L,?_,?_,?_⟩
  · unfold lower at lo
    by_cases cap : N=1 <;> simp [L,cap] <;> split_ifs at lo <;> omega
  · have x : L.image (fun _ => 0) ⊆ ({0} : Finset ℕ) := by simp [Finset.subset_iff]
    exact (Finset.card_le_card x).trans (by simp [one])
  intro x cap pre
  have high := cap.trans h
  refine ⟨?_,first_group high pre⟩
  have := (query_first x).1.1
  unfold L greedy; split_ifs <;> simp; omega

theorem trade (N b c : ℕ) : tagged N b c ↔
    lower N ≤ b ∧ (0<N → 1≤c ∧ Nat.primeCounting N+1 ≤ b+c) := by
  constructor
  · intro v
    have a := shows v
    refine ⟨?_,?_⟩
    · unfold lower
      split_ifs with h k
      · rw [visible_price] at a
        by_cases z : b=0
        · rw [z,greedy_endpoints.1] at a;omega
        omega
      · rw [visible_price] at a
        by_contra! x
        have y := grows.monotone (show b ≤ 1 by omega)
        rw [greedy_endpoints.2.1] at y
        omega
      · exact (addresses (by omega)).mp a
    · intro pos
      refine ⟨?_,tag_needed pos v⟩
      obtain ⟨f,t,d,L,_,k,ok⟩ := v
      have mem := (ok (tight 1 (by decide)) (by rw [tight_ask];exact pos)
        (tight_clear (by decide))).1
      exact (Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem t mem⟩).trans_le k
  · rintro ⟨lo,price⟩
    by_cases z : N≤3
    · exact small z lo (fun h => (price h).1)
    have h := price (by omega)
    simp only [lower,ite_eq_right (by omega : ¬ N≤1),ite_eq_right z] at lo
    have p : 2 ≤ Nat.primeCounting N := by
      apply le_trans _ (Nat.monotone_primeCounting (by omega : 4 ≤ N))
      rw [←Nat.primesLE_card_eq_primeCounting]; decide +kernel
    exact feasible (j:=Nat.primeCounting N-b) (by omega) (by omega)

end ReturnRoad
