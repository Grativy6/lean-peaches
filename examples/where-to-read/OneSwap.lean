import Afterward

/-! The difference persists if the selector can see every field of the case
and may reassign every starting position. Only the menu is held fixed. -/
namespace PrimeWorkshop.Column
open Handle

def canTag (L : Finset ℕ) (c : ℕ) :=
  ∃ (tag : ℕ → ℕ) (decode : ℕ → ℕ → ℕ), (L.image tag).card ≤ c ∧
    ∀ x : Case, ask x ≤ 23 → clear x →
      ∃ i ∈ L, good (fun j => decode (tag j)) x i

def holes (L : Finset ℕ) (pairs : List (ℕ × ℕ)) :=
  ∀ w ∈ pairs, 0 < w.1 ∧ w.1 ≤ 23 ∧ w.1 < w.2 ∧ w.2.Prime ∧
    ∀ i ∈ L, i < w.1 ∨ w.2 ≤ i

theorem missed {L : Finset ℕ} {pairs : List (ℕ × ℕ)} {c : ℕ}
    (absent : holes L pairs) (ok : canTag L c) :
    (pairs.map Prod.snd).toFinset.card ≤ c := by
  obtain ⟨tag,decode,le,h⟩ := ok
  have subset : (pairs.map Prod.snd).toFinset ⊆ (L.image tag).image (fun t => decode t 1) := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨lo,cap,lt,pr,out⟩ := absent w hw
    let x := pureCase lo lt pr
    have atX : ask x = w.1 := pure_ask ..
    obtain ⟨i,mem,a,b,eq⟩ := h x (atX.le.trans cap) (pure_clear lo lt pr)
    have unit : reading x.n x.g i = 1 := by
      apply Nat.Coprime.gcd_eq_one
      apply pr.coprime_iff_not_dvd.mpr
      intro d
      obtain ⟨left,right⟩ := band.mp (show hit x i from ⟨a,b,Nat.dvd_gcd (dvd_refl _) d⟩)
      rw [atX] at left
      exact (out i mem).elim (not_lt.mpr left) (not_le.mpr right)
    rw [unit] at eq
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ mem,eq⟩
  exact (Finset.card_le_card subset).trans (Finset.card_image_le.trans le)

theorem one_swap :
    greedySet = {1,3,6,12,18,28} ∧ sent 3 = {1,2,6,12,18,28} ∧
    sent 3 = insert 2 (greedySet.erase 3) := by decide +kernel

theorem fixed_greedy (c : ℕ) : canTag greedySet c ↔ 5 ≤ c := by
  constructor
  · intro h
    have gaps : holes greedySet signals := by unfold holes;decide +kernel
    exact (show 5 ≤ (signals.map Prod.snd).toFinset.card by decide).trans (missed gaps h)
  intro le
  obtain ⟨t,f,cap,ok⟩ := (greedy_cost c).mpr le
  exact ⟨t,f,cap,fun x bound pre => ⟨_,ok x bound pre⟩⟩

theorem fixed_swap (c : ℕ) : canTag (sent 3) c ↔ 4 ≤ c := by
  constructor
  · intro h
    have gaps : holes (sent 3) signals.tail := by unfold holes;decide +kernel
    exact (show 4 ≤ (signals.tail.map Prod.snd).toFinset.card by decide).trans (missed gaps h)
  intro le
  obtain ⟨_,cap,agendaOk⟩ := tables 3 (by decide)
  refine ⟨label 3,decode,cap.le.trans le,?_⟩
  intro x bound pre
  have mem := ask_mem bound
  exact ⟨_,Finset.mem_image_of_mem _ mem,realizes bound pre (agendaOk _ mem)⟩

/-- Same test integer and same reading. The selected address distinguishes
a hit for 7 from a miss that identifies 11 under the second policy. -/
def other : Case := ⟨7,7,77,by norm_num [target],by decide⟩
def hidden : Case := ⟨18,11,77,by norm_num [target],by decide⟩

theorem same_reading :
    clear other ∧ clear hidden ∧
    chooseColumn 3 (ask other) = 1 ∧ chooseColumn 3 (ask hidden) = 12 ∧
    reading other.n other.g 1 = 7 ∧ reading hidden.n hidden.g 12 = 7 ∧
    other.p = 7 ∧ hidden.p = 11 := by unfold clear;decide +kernel

#print axioms one_swap
#print axioms fixed_greedy
#print axioms fixed_swap
#print axioms same_reading
end PrimeWorkshop.Column
