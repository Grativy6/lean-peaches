import Seventeen
import Omissions
import Mathlib.Data.Nat.BitIndices

namespace OneCount
open BinarySlices BinarySlices.Ticket Finset

abbrev Row := Model
def A : Row := 0
def B : Row := 1
def C : Row := 2
def top (e : ℕ) := 4*2^e+1
noncomputable def weights (e : ℕ) (i : Row) :=
  if i=0 then edge else if i=1 then twice e else bumped (e+1) 2

def picks (e : ℕ) (i : Row) (t k : ℕ) :=
  ∃ s ⊆ range (e+2), mass (weights e i) s = t ∧ s.card=k
def available (e : ℕ) (i : Row) (t : ℕ) := ∃ k,picks e i t k
def pop (z : ℕ) := z.bitIndices.length
def mask (z : ℕ) := z.bitIndices.toFinset

theorem bounded {e t k : ℕ} {i : Row} (h : picks e i t k) : k ≤ e+2 := by
  obtain ⟨s,sub,_,eq⟩ := h
  simpa [eq] using card_le_card sub

theorem actual (e : ℕ) (i : Row) (x : ℕ) :
    available e i x ↔ x ∈ Seven.row (2^e) i := by
  rw [Seven.actual,sheet]
  have eq : (if i = 0 then spectrum edge (range (e + 2))
      else if i = 1 then spectrum (twice e) (range (e + 2))
      else spectrum (bumped (e+1) 2) (range (e + 2))) =
      spectrum (weights e i) (range (e+2)) := by unfold weights;split_ifs <;> rfl
  rw [eq,attained]
  exact ⟨by rintro ⟨_,s,a,b,_⟩;exact ⟨s,a,b⟩,by rintro ⟨s,a,b⟩;exact ⟨_,s,a,b,rfl⟩⟩

theorem inject (e : ℕ) (i : Row) : apart (weights e i) (range (e+2)) 1 := by
  unfold weights
  split
  · exact (edge_works _ (by omega)).2
  split
  · exact twice_sep e
  exact bump_sep (e+1) 2

theorem whole (e : ℕ) (i : Row) : mass (weights e i) (range (e+2)) = top e := by
  have eq : (top e : ℝ) = (2:ℝ)^(e+2)+1 := by
    simp [top,pow_add]
    ring
  rw [eq]
  unfold weights
  split
  · exact (edge_works _ (by omega)).1
  split
  · exact twice_sum e
  rw [bump_total]
  ring

theorem reflected {e t k : ℕ} {i : Row} (h : picks e i t k) (b : t ≤ top e) :
    picks e i (top e-t) (e+2-k) := by
  obtain ⟨s,sub,p,rfl⟩ := h
  refine ⟨range (e+2) \ s,sdiff_subset,?_,by rw [card_sdiff_of_subset sub,card_range]⟩
  have h := sum_sdiff (f:=weights e i) sub
  change mass _ _ + mass _ _ = mass _ _ at h
  rw [whole,p] at h
  rw [Nat.cast_sub b]
  exact eq_sub_of_add_eq h

theorem reflected_exists {e t : ℕ} (b : t ≤ top e) (i : Row) :
    available e i t ↔ available e i (top e-t) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨_,reflected h b⟩
  · rintro ⟨k,h⟩
    have inv := reflected h (Nat.sub_le (top e) t)
    rw [Nat.sub_sub_self b] at inv
    exact ⟨_,inv⟩

theorem fits {z e : ℕ} (a : z < 2^e) : mask z ⊆ range e := by
  intro i hi
  have v := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)
  rw [mem_range]
  by_contra! ne
  exact a.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) ne).trans v)

theorem pop_card (z : ℕ) : (mask z).card=pop z :=
  List.toFinset_card_of_nodup Nat.bitIndices_nodup

theorem value (z : ℕ) : mass (fun i => (2:ℝ)^i) (mask z) = z := by
  have h : ∑ i ∈ mask z, (2:ℕ)^i = z := by
    rw [mask,List.sum_toFinset _ Nat.bitIndices_nodup,Nat.sum_map_two_pow_bitIndices]
  have u := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at u
  exact u

theorem raised (z j : ℕ) : mass (bumped j 1) (mask z) =
    (z:ℝ) + if j ∈ mask z then 1 else 0 := by
  have h := value z
  simp only [mass,bumped,sum_add_distrib,sum_ite_eq',Nat.cast_one] at *
  rw [h]

theorem edge_value (z : ℕ) : mass edge (mask z) =
    (z : ℝ) + (if z%2=1 then 1 else 0) + (if z/2%2=1 then 1 else 0) := by
  have e (j : ℕ) : edge j = bumped 0 1 j + if j=1 then 1 else 0 := by
    by_cases h : j=0
    · subst j; norm_num [edge,bumped]
    by_cases k : j=1
    · subst j; norm_num [edge,bumped]
    simp [edge,bumped,h,k]
  have h : mass edge (mask z) = mass (bumped 0 1) (mask z) +
      (if 1 ∈ mask z then 1 else 0) := by
    simp only [mass,e,sum_add_distrib,sum_ite_eq']
  rw [h,raised]
  simp [mask,Nat.mem_bitIndices,Nat.testBit_succ,Nat.testBit_zero]
end OneCount
