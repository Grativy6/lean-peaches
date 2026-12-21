import TwoForks

/- Lift the two chosen arms to an actual nonnegative counted tree,
   fixed before and at the reset. -/
noncomputable section
namespace Redistribute
open GapWord Pattern Flow Masks Finset FreePlan TwoForks Hidden Earned
variable {w : Rates} {N D : ℕ} {x y : Word → ℕ}

def tree (w : Rates) (N : ℕ) (x y : Word → ℕ) : Tree :=
  fun u => factor N x y u * weight w u

theorem correction (a : optimal w 0 N D) (g : Game N x y) (p : Word) :
    ((if p.length=N then one x p else 0) + (if p.length=N+1 then two x y p else 0))=0 ∨
      weight w (false::p)=weight w (true::p) := by
  by_cases quiet : GapWord.last p=0
  · left
    have q (n : ℕ) (v : Word → ℝ) (z : Pulse.zero n v) :
        (if p.length=n then v p else 0)=0 := by
      split
      next l => exact Pulse.quiet z p l quiet
      rfl
    rw [q _ _ (first g),q _ _ (second g),zero_add]
  by_cases pos : p.length=N ∨ p.length=N+1
  · right
    have len := in_range p
    apply mul_left_cancel₀ (Packets.price a).ne'
    simp only [weight,GapWord.last,List.length_cons]
    rw [Copies.table a (by omega) _ (by omega),Copies.table a (by omega) _ le_rfl,
      ite_eq_right quiet,ite_eq_right (by omega : p.length+1≠0)]
  rw [not_or] at pos
  left;rw [ite_eq_right pos.1,ite_eq_right pos.2,zero_add]

theorem fork (a : optimal w 0 N D) (g : Game N x y) (p : Word) :
    tree w N x y p=tree w N x y (false::p)+tree w N x y (true::p) := by
  unfold tree
  rw [move g,move g,cylinder a.1.1 p]
  simp only [Tilt.sign,Bool.false_eq_true,ite_false,ite_true]
  rcases correction a g p with e|e <;> rw [e] <;> ring

theorem late (a : optimal w 0 N D) (g : Game N x y) (u : Word) (l : N+2≤u.length) :
    0≤tree w N x y u ∧ ∃ j : ℕ, D*tree w N x y u=j := by
  obtain ⟨q,e⟩ := integer g u l
  obtain ⟨i,c⟩ := (Exchange.counted_all a _).2 u rfl
  rw [tree,e]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (paid a.1.1 u),
    q*i,by rw [mul_left_comm,c,Nat.cast_mul]⟩

theorem reads (a : optimal w 0 N D) (g : Game N x y) : Shows (tree w N x y) w := by
  refine ⟨?_,fork a g,?_⟩
  · have back (i : ℕ) (u : Word) (le : N+2≤u.length+i) : 0≤tree w N x y u := by
      induction i generalizing u with
      | zero => exact (late a g u le).1
      | succ i ih =>
        rw [fork a g u]
        exact add_nonneg (ih _ (by simp;omega)) (ih _ (by simp;omega))
    exact fun u => back (N+2) u (by omega)
  intro n r f le
  unfold tree factor
  simp only [add_mul,one_mul,sum_add_distrib,
    Pulse.cell (w:=w) N (one x) n r f le,Pulse.cell (w:=w) (N+1) (two x y) n r f le,
    add_zero,(canonical a.1.1).totals n r f le]

theorem counted (a : optimal w 0 N D) (g : Game N x y) (n : ℕ) :
    Hidden.counted (tree w N x y) n D :=
  Coverage.earlier (reads a g) (show n≤n+(N+2) by omega)
    ⟨(Report.bridge.mp a.1).2.1.1,fun u h => (late a g u (by omega)).2⟩

theorem arms (a : optimal w 0 N D) (g : Game N x y) (p : Word) (l : p.length=N) :
    D * Totals.hc (tree w N x y) p=x p ∧ D * Totals.ch (tree w N x y) p=y p := by
  obtain ⟨_,hc,ch,_⟩ := counts g p l
  constructor
  · unfold Totals.hc tree
    rw [hc,mul_left_comm,weight,GapWord.last,List.length_cons,List.length_cons,l,
      Together.paid a,mul_one]
  unfold Totals.ch tree
  rw [ch,mul_left_comm,Packets.child a (N:=N) (by simp [l]) (by simp [GapWord.last]),mul_one]

end Redistribute
