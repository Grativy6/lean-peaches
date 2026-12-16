import Shapes

/-! Two disjoint places to hide the truth. A batch must budget
for each witness separately, even when later batches can adapt. -/
namespace Mailing
open Finset

def agree (a b : World) : Mask := fun z => decide (yes a z = yes b z)
def whole (i : Name) : Mask := fun z => decide (z.1 = i)
def rest (i : Name) : Pool := fun w => ∀ x, whole i x = true → yes w x = true
def doublePair (S : Pool) := ∃ a b c d : World, S a ∧ S b ∧ S c ∧ S d ∧
  a.1 ≠ b.1 ∧ c.1 ≠ d.1 ∧ ∀ z, yes a z = yes b z ∨ yes c z = yes d z

theorem remaining (i : Name) : doublePair (rest i) := by
  let j := next i
  let k := next j
  refine ⟨altered (j,false) (k,false),altered (k,false) (j,false),
    altered (j,true) (k,true),altered (k,true) (j,true),?_⟩
  unfold rest j k
  fin_cases i <;> decide +kernel

theorem observe_yes (i : Name) : child full (whole i) (next i,none) = rest i := by
  have reply : ∀ j : Name, ∀ z : Slot, whole j z = true → yes (next j,none) z = true := by
    decide +kernel
  funext w
  apply propext
  constructor
  · exact fun h x hx => (h.2 x hx).trans (reply i x hx)
  exact fun h => ⟨trivial,fun x hx => (h x hx).trans (reply i x hx).symm⟩

theorem double_open {S : Pool} (wit : doublePair S) : ¬solved S := by
  obtain ⟨a,b,_,_,ha,hb,_,_,ne,_⟩ := wit
  exact fun h => ne (h a b ha hb)

theorem agreement_open {S : Pool} {a b : World} (ha : S a) (hb : S b) (ne : a.1 ≠ b.1) :
    ¬solved (child S (agree a b) a) := by
  intro sol
  exact ne (sol a b ⟨ha,fun _ _ => rfl⟩ ⟨hb,fun x e => (of_decide_eq_true e).symm⟩)

theorem double_size {r s d : ℕ} {S : Pool} {m : Batch} (wit : doublePair S)
    (len : size m ≤ d+s)
    (more : ∀ k w, missed m k < d → wins r (child S k w) (d-missed m k) (d+s-size m)) :
    size m ≤ 2*s := by
  obtain ⟨a,b,c,u,ha,hb,hc,hu,ne,diff,cover⟩ := wit
  have l := retained_le len more (agreement_open ha hb ne)
  have r := retained_le len more (agreement_open hc hu diff)
  have add : size m ≤ heard m (agree a b) + heard m (agree c u) := by
    rw [heard,heard,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    rcases cover x with e|e
    · simp [agree,e]
    simp [agree,e]
  omega

theorem double_lower {r s d : ℕ} {S : Pool} (wit : doublePair S)
    (win : wins (r+1) S d (d+s)) : d ≤ (2*r+1)*s := by
  induction r generalizing d with
  | zero =>
    rcases win with z|⟨m,len,more⟩
    · omega
    obtain ⟨a,b,c,u,ha,hb,hc,hu,ne,diff,cover⟩ := wit
    have need (x y : World) (hx : S x) (hy : S y) (neq : x.1 ≠ y.1) :
        d ≤ missed m (agree x y) := by
      by_contra! small
      rcases more (agree x y) x small with bad|solved
      · omega
      exact agreement_open hx hy neq solved
    have add : missed m (agree a b) + missed m (agree c u) ≤ size m := by
      rw [missed,missed,←sum_add_distrib]
      apply sum_le_sum
      intro x _
      rcases cover x with e|e
      · simp [agree,e]; split <;> simp
      simp [agree,e]; split <;> simp
    have l := need a b ha hb ne
    have t := need c u hc hu diff
    simp
    omega
  | succ r ih =>
    rcases win with z|⟨m,len,more⟩
    · omega
    have le := double_size wit len more
    have eq : (2*(r+1)+1)*s = (2*r+1)*s + 2*s := by ring
    by_cases low : size m < d
    · have t := blank_path more
      rw [show d+s-size m = (d-size m)+s by omega] at t
      have := ih t
      omega
    omega

end Mailing
