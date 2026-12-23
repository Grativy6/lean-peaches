import DuoLabels
import OrdinaryWords

noncomputable section
namespace Stripes.Duo
open Deep Finset
open scoped Classical

variable {t j : ℕ}

def oddFree (t : ℕ) := (range (4^t)).filter fun i => oddAt t i ≠ .lost
def evenFree (t : ℕ) := (range (4^t)).filter fun i => evenAt t i ≠ .lost
def joint (t : ℕ) := (evenFree t).filter fun i => oddAt t i ≠ .lost
def unresolved (t : ℕ) := (joint t).filter fun i => evenAt t i=.pending
def settled (t : ℕ) := (joint t).filter fun i => evenAt t i=.divided
def crossed (t : ℕ) := (range (4^t)).filter fun i => cross i=true

theorem joint_iff : j ∈ joint t ↔ j<4^t ∧ evenAt t j≠.lost ∧ oddAt t j≠.lost := by
  simp [joint,evenFree,and_assoc]

theorem settled_iff :
    j ∈ settled t ↔ j<4^t ∧ evenAt t j=.divided ∧ oddAt t j≠.lost := by
  rw [settled,mem_filter,joint_iff]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,
    fun h => ⟨⟨h.1,by rw [h.2.1];decide,h.2.2⟩,h.2.1⟩⟩

theorem odd_count (old : 2 ≤ t) (cap : t ≤ 38) : 4*(oddFree t).card=4^t := by
  have eq : count 59 10 7 1 1 t .lost=((range (4^t)).filter fun i => oddAt t i=.lost).card := by
    rw [count,show widthAt 7 1=7 by rfl]
    have step (i : ℕ) : extend 59 7 i=128*i+59 := by
      rw [extend,add_comm];rfl
    congr 1
    apply filter_congr
    intro i _
    rw [step];rfl
  have score := (at_ten old cap).2.1
  rw [eq] at score
  have both := card_filter_add_card_filter_not (s:=range (4^t)) (fun i => oddAt t i=.lost)
  rw [card_range] at both
  change _+(oddFree t).card=4^t at both
  omega

theorem even_count (old : 2 ≤ t) (cap : t ≤ 38) :
    12*(evenFree t).card=4^t+32 ∧
      ((range (4^t)).filter fun i => evenAt t i=.pending).card=4 := by
  have eq (s : Verdict) : count 78 10 7 1 1 t s =
      ((range (4^t)).filter fun i => evenAt t i=s).card := by
    rw [count,show widthAt 7 1=7 by rfl]
    have step (i : ℕ) : extend 78 7 i=128*i+78 := by
      rw [extend,add_comm];rfl
    congr 1
    apply filter_congr
    intro i _
    rw [step];rfl
  obtain ⟨pending,score⟩ := (at_ten old cap).2.2
  rw [eq] at pending score
  have both := card_filter_add_card_filter_not (s:=range (4^t)) (fun i => evenAt t i=.lost)
  rw [card_range] at both
  change _+(evenFree t).card=4^t at both
  exact ⟨by omega,pending⟩

theorem crossed_count (old : 3 ≤ t) : 16*(crossed t).card=4^t := by
  have eq : crossed t=RunMass.before (4^t) 5 {4,27} := by
    ext i
    simp [crossed,RunMass.before,cross]
  have times : 2^5 ∣ 4^t := dvd_trans (by decide : 2^5 ∣ 4^3) (pow_dvd_pow _ old)
  obtain ⟨n,hn⟩ := times
  rw [eq,hn,RunMass.period (by simp),show ({4,27}:Finset ℕ).card=2 by decide]
  omega

theorem remove_cross (old : 3 ≤ t) :
    (joint t).card+(crossed t).card=(evenFree t).card := by
  have eq : (evenFree t).filter (fun j => oddAt t j=.lost)=crossed t := by
    ext i
    simp only [evenFree,mem_filter,crossed,and_assoc,crossing old]
  rw [joint,← eq,add_comm]
  exact card_filter_add_card_filter_not _

theorem four_pending (old : 3 ≤ t) (cap : t ≤ 38) : (unresolved t).card=4 := by
  have same : unresolved t=(range (4^t)).filter fun i => evenAt t i=.pending := by
    ext i
    rw [unresolved,mem_filter,joint_iff,mem_filter,mem_range]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
    rintro ⟨small,wait⟩
    have no : evenAt t i≠.lost := by rw [wait];decide
    refine ⟨⟨small,no,?_⟩,wait⟩
    intro loss
    have stop := cross_divided old ((crossing old i).mp ⟨no,loss⟩)
    rw [stop] at wait
    contradiction
  rw [same]
  exact (even_count (by omega) cap).2

theorem joint_partition (t : ℕ) :
    (settled t).card+(unresolved t).card=(joint t).card := by
  have same : (joint t).filter (fun i => ¬evenAt t i=.divided)=unresolved t := by
    ext i
    rw [mem_filter,unresolved,mem_filter]
    apply and_congr_right
    intro mem
    have := (joint_iff.mp mem).2.1
    cases eq : evenAt t i <;> simp_all
  rw [settled,← same]
  exact card_filter_add_card_filter_not _

/-- On the 4^t common continuations the two marginal tests are
    dependent. Independence overestimates the number of settled pairs
    by one word and underestimates the number still eligible by two. -/
theorem correction (old : 3 ≤ t) (cap : t ≤ 38) :
    4*(oddFree t).card=4^t ∧ 12*(evenFree t).card=4^t+32 ∧
    4*(joint t).card=(evenFree t).card+8 ∧ (unresolved t).card=4 ∧
    4*(settled t).card+8=(evenFree t).card ∧
    3*(joint t).card=4^(t-2)+8 ∧ 3*(settled t).card+4=4^(t-2) := by
  have odds := odd_count (by omega) cap
  have evens := (even_count (by omega) cap).1
  have less := crossed_count old
  have remove := remove_cross old
  have four := four_pending old cap
  have whole := joint_partition t
  have big : 4^t=16*4^(t-2) := by
    change 4^t=4^2*4^(t-2)
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  exact ⟨odds,evens,by omega,four,by omega,by omega,by omega⟩

end Stripes.Duo
