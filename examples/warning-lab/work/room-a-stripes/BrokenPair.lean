import ContinuationMirror

noncomputable section
namespace Stripes.Continue
open Center Density Run Reflection Finset
open Window.Settling (cleared)
open scoped Classical

variable {k l x a d p n N i j : ℕ}

def leftIndex (k a d : ℕ) := symbol k (a+2^d) (d+2)
def rightIndex (k a d : ℕ) := symbol k (a+2^d+2^(d+1)) (d+2)

theorem Transfer.balance (t : Transfer k a n p d) :
    0 < leftIndex k a d ∧ 0 < rightIndex k a d ∧
    costAt k a d + leftIndex k a d + rightIndex k a d=4 := by
  have short := two_more (by have := t.terms.1;omega : 5 ≤ d)
  have l := t.children le_rfl short 0 (by decide)
  have r := t.children le_rfl short 1 (by decide)
  rw [mul_zero,add_zero] at l
  rw [mul_one] at r
  have lo : a+2^d < 2^(d+1) := by have := t.seed.1;rw [pow_succ];omega
  have eq := Flow.balance k lo
  rw [t.triple] at eq
  exact ⟨by unfold leftIndex;omega,by unfold rightIndex;omega,eq⟩

def result (L R LL RR : Prop) : ℕ × ℕ × ℕ :=
  if L then
    if R then (2,2,0) else if LL then (3,1,0) else (1,1,2)
  else if R ∧ RR then (1,3,0) else (1,1,2)

theorem read_result {L R LL RR : Prop} {l r c : ℕ}
    (row : Branch L R LL RR (l-1) (r-1))
    (bill : 0 < l ∧ 0 < r ∧ c+l+r=4) : (l,r,c)=result L R LL RR := by
  generalize ll : l-1=u at row
  generalize rr : r-1=v at row
  cases row <;> unfold result <;> split_ifs <;>
    first | (exfalso;tauto) | (simp only [Prod.mk.injEq];omega)

theorem result_flip (L R LL RR SS : Prop) (turn : R → (SS ↔ ¬RR)) :
    let (l,r,c) := result L R LL RR
    let (l',r',c') := result L R LL SS
    l=l' ∧ (c≠c' ↔ ¬L ∧ R) ∧
      (c≠c' ↔ r=3 ∨ r'=3) ∧
      (c≠c' → (r=3 ∧ r'=1 ∧ c=0 ∧ c'=2 ∨ r=1 ∧ r'=3 ∧ c=2 ∧ c'=0)) := by
  by_cases l : L
  · by_cases r : R
    · simp [result,l,r]
    · by_cases deep : LL <;> simp [result,l,r,deep]
  · by_cases r : R
    · have eq := turn r
      by_cases deep : RR <;> simp [result,l,r,eq,deep]
    · simp [result,l,r]

theorem logical_flip {L R LL RR SS : Prop} {l r l' r' c c' : ℕ}
    (first : Branch L R LL RR (l-1) (r-1))
    (second : Branch L R LL SS (l'-1) (r'-1))
    (turn : R → (SS ↔ ¬RR))
    (old : 0 < l ∧ 0 < r ∧ c+l+r=4)
    (new : 0 < l' ∧ 0 < r' ∧ c'+l'+r'=4) :
    l=l' ∧ (c≠c' ↔ ¬L ∧ R) ∧
      (c≠c' ↔ r=3 ∨ r'=3) ∧
      (c≠c' → (r=3 ∧ r'=1 ∧ c=0 ∧ c'=2 ∨ r=1 ∧ r'=3 ∧ c=2 ∧ c'=0)) := by
  have eq := result_flip L R LL RR SS turn
  rw [← read_result first old,← read_result second new] at eq
  exact eq

theorem comparison (t : Transfer k a n p d) (pair : ChildPair a d k l)
    (cover : tri (d+2) ≤ N) (short : N < 2^d) :
    leftIndex k a d=leftIndex l a d ∧
    (costAt k a d≠costAt l a d ↔ ¬checkAt k a d N p 0 1 ∧ checkAt k a d N p 1 1) ∧
    (costAt k a d≠costAt l a d ↔ rightIndex k a d=3 ∨ rightIndex l a d=3) ∧
    (costAt k a d≠costAt l a d →
      (rightIndex k a d=3 ∧ rightIndex l a d=1 ∧ costAt k a d=0 ∧ costAt l a d=2 ∨
       rightIndex k a d=1 ∧ rightIndex l a d=3 ∧ costAt k a d=2 ∧ costAt l a d=0)) := by
  have next := t.reflect (child_to_parent t pair)
  obtain ⟨l1,r1,l2,r2⟩ := child_digits t pair ((tri_mono (Nat.le_succ _)).trans cover) short
  have other := next.fork cover short
  rw [l1,r1,l2] at other
  exact logical_flip (t.fork cover short) other r2 t.balance next.balance

theorem breakdown (t : Transfer k a n p d) (pair : ChildPair a d k l) :
    leftIndex k a d=leftIndex l a d ∧
     (costAt k a d≠costAt l a d ↔ rightIndex k a d=3 ∨ rightIndex l a d=3) := by
  have eq := comparison t pair le_rfl (two_more (by have := t.terms.1;omega))
  exact ⟨eq.1,eq.2.2.1⟩

end Stripes.Continue
