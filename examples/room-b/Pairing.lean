import Coverage

/- A packet is the two copies arriving along one parent history.
   With at most two different allocations in a cell, an allocation
   other than one each way is possible precisely at even cell size.
   The tag is attached to a parent, never to an individual copy. -/
noncomputable section
namespace Pairing
open GapWord Finset

def bit (S : Finset Word) (y : Word → ℝ) :=
  ∃ a b : ℝ, ∀ v∈S, y v=a ∨ y v=b

def valid (S : Finset Word) (y : Word → ℝ) :=
  (∀ u∈S, y u=0 ∨ y u=1 ∨ y u=2) ∧ ∑ u ∈ S, y u = (S.card:ℝ)

variable {S : Finset Word} {y : Word → ℝ} {u : Word}

theorem even (a : valid S y) (b : bit S y) (inS : u∈S) (diff : y u≠1) : Even S.card := by
  have both : (∃ q∈S, y q=0) ∧ (∃ p∈S, y p=2) := by
    have tot : (∑ v ∈ S, y v)=(∑ _v ∈ S, (1:ℝ)) := by simp [a.2]
    constructor
    · by_contra! no
      have lower : ∀ v∈S, (1:ℝ)≤y v := by
        intro v h
        rcases (a.1 v h).resolve_left (no v h) with e|e <;> rw [e]
        norm_num
      exact diff ((sum_eq_sum_iff_of_le lower).mp tot.symm _ inS).symm
    by_contra! no
    have upper : ∀ v∈S, y v≤1 := by
      intro v h
      rcases a.1 v h with e|e|e
      · rw [e];norm_num
      · rw [e]
      exact (no v h e).elim
    exact diff ((sum_eq_sum_iff_of_le upper).mp tot _ inS)
  obtain ⟨⟨q,m,hq⟩,⟨p,n,hp⟩⟩ := both
  obtain ⟨x,z,g⟩ := b
  have sides (v : Word) (l : v∈S) : y v=0 ∨ y v=2 := by
    rcases g p n with t|t <;> rcases g q m with i|i <;> rcases g v l with e|e <;>
      first | left;linarith | right;linarith
  have t : (S.card:ℝ)=2*((S.filter fun v => y v=2).card:ℝ) := by
    rw [← a.2,← sum_boole,mul_sum]
    refine sum_congr rfl fun v h => ?_
    rcases sides v h with eq|eq <;> rw [eq] <;> norm_num
  exact ⟨_,by rw [← two_mul];exact_mod_cast t⟩

theorem split (inS : u∈S) (e : Even S.card) (edge : Bool) :
    ∃ y, valid S y ∧ (∀ v∈S, y v=0 ∨ y v=2) ∧ y u=if edge then 2 else 0 := by
  obtain ⟨k,hk⟩ := e
  have pos := card_pos.mpr ⟨_,inS⟩
  have l : k ≤ (S.erase u).card := by rw [card_erase_of_mem inS];omega
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq l
  have sep : u∉A := fun z => (notMem_erase u S) (sub z)
  have inside : A ⊆ S := fun _ h => (mem_erase.mp (sub h)).2
  let f : Word → ℝ := fun v => if v ∈ A then 2 else 0
  have sum : (∑ v∈S, f v)=S.card := by
    unfold f
    rw [sum_ite_mem S A (fun _ => (2:ℝ)),inter_eq_right.mpr inside,sum_const,
      nsmul_eq_mul,size,hk,Nat.cast_add]
    ring
  cases edge
  · refine ⟨f,⟨fun v _ => ?_,sum⟩,fun v _ => ?_,by simp [f,sep]⟩ <;>
      by_cases g : v∈A <;> simp [f,g]
  refine ⟨fun v => 2-f v,⟨fun v _ => ?_,?_⟩,fun v _ => ?_,by simp [f,sep]⟩
  · by_cases g : v∈A <;> simp [f,g]
  · rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum]
    ring
  by_cases g : v∈A <;> simp [f,g]

end Pairing
