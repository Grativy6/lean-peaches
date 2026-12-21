import Tilt
import Capacity

/- A simultaneous stress test. Both displayed clocks and every cell
   mass agree for all times. The past is left unchanged through one
   more gap, and no equal case is split. -/
noncomputable section
namespace Exchange
open Pattern Flow GapWord Masks Tilt TruePair Hidden Earned Finset
variable {w : Rates} {D b N : ℕ}

def altered (w : Rates) (p q : Word) : Tree :=
  fun u => (1+bias p q u)*weight w u

theorem reads {p q : Word} (len : p.length=q.length) (view : clocks p=clocks q)
    (a : Law w)
    (fair : ∀ u, u=p ∨ u=q → weight w (false::u)=weight w (true::u)) :
    Shows (altered w p q) w := by
  refine ⟨fun u => mul_nonneg ?_ (paid a u),?_,?_⟩
  · rcases three p q len u with z|z|z <;> rw [z] <;> norm_num
  · intro u
    simp only [altered,bias,sign,ite_true,Bool.false_eq_true,ite_false]
    rw [cylinder a u]
    by_cases e : u=p ∨ u=q
    · rw [fair u e]
      ring
    rw [not_or] at e
    simp only [spike,ite_eq_right e.1,ite_eq_right e.2]
    ring
  intro n r f l
  rw [← (canonical a).totals n r f l]
  have diff : (∑ u ∈ fibre n r f, bias p q u * weight w u)=0 := by
    calc
      _ = ∑ u ∈ fibre n r f, bias p q u * w n r := by
        refine sum_congr rfl fun u h => ?_
        obtain ⟨v,g,_⟩ := (member _ _ _ _).mp h
        rw [weight,v,g]
      _ = 0 := by rw [← sum_mul,invisible p q len view n r f l,zero_mul]
  simp only [altered,add_mul,one_mul,sum_add_distrib,diff,add_zero]

theorem counted_all (a : optimal w b N D) : ∀ n, Hidden.counted (weight w) n D := by
  have eq := Capacity.implementation a
  have dp := (Report.bridge.mp a.1).2.1.1
  intro n
  apply canonical_units
  obtain ⟨pos,atoms⟩ := IntegerLaw.counted_all dp n
  refine ⟨pos,fun r l => ?_⟩
  rw [eq n r l]
  exact atoms r l

theorem counted_swap {p q : Word} (len : p.length=q.length)
    (a : optimal w b N D) : ∀ n, Hidden.counted (altered w p q) n D := by
  intro n
  obtain ⟨dp,c⟩ := counted_all a n
  refine ⟨dp,fun u l => ?_⟩
  obtain ⟨m,v⟩ := c u l
  rw [altered,mul_left_comm,v]
  rcases three p q len u with z|z|z
  · exact ⟨0,by rw [z];ring⟩
  · exact ⟨m,by rw [z];ring⟩
  exact ⟨2*m,by rw [z];push_cast;ring⟩

theorem equal_children (a : optimal w 0 N D) (p : Word) (l : p.length=N) :
    weight w (false::true::p) = weight w (true::true::p) := by
  have dp : (0:ℝ)<D := by exact_mod_cast (Report.bridge.mp a.1).2.1.1
  apply mul_left_cancel₀ dp.ne'
  simp only [weight,last,List.length_cons,l]
  rw [Copies.table a (by omega) _ (by omega),Copies.table a (by omega) _ le_rfl]
  simp

theorem avoid {p q : Word} (lend : p.length=q.length) (same : changes p=changes q)
    (diff : p≠q) (a : optimal w 0 p.length D) :
    ∃ μ, Shows μ w ∧ (∀ n, Hidden.counted μ n D) ∧
      (∀ u : Word, u.length ≤ p.length+1 → μ u=weight w u) ∧ ¬history μ p 3 := by
  let A := true::p
  let B := true::q
  have len : A.length=B.length := by simp [A,B,lend]
  have view : clocks A=clocks B := by simp [A,B,clocks,last,changes,same,lend]
  have fair : ∀ u, u=A ∨ u=B → weight w (false::u)=weight w (true::u) := by
    rintro _ (rfl|rfl)
    · exact equal_children a p rfl
    exact equal_children a q lend.symm
  refine ⟨altered w A B,reads len view a.1.1 fair,counted_swap len a,?_,?_⟩
  · intro u l
    simp [altered,untouched A B len u l]
  have ne : A≠B := fun e => diff (List.cons.inj e).2
  have cut : altered w A B (true::false::A)=0 := by
    have na : false::A ≠ A := fun e => by have := congrArg List.length e;simp at this
    have nb : false::A ≠ B := fun e => by have := congrArg List.length e;simp at this;omega
    have start := untouched A B len A le_rfl
    rw [altered,bias,bias,start]
    simp [sign,spike,na,nb,ne]
  intro seen
  have l : 0<altered w A B (true::false::A) := ((only _ _).mp seen).2
  exact l.ne' cut

theorem sharp {p : Word} (a : optimal w 0 p.length D) :
    (∀ μ, Shows μ w → (∀ n, Hidden.counted μ n D) → history μ p 3) ↔ uniqueCount p := by
  constructor
  · intro yes q l c
    by_contra neq
    obtain ⟨μ,h,u,_,no⟩ := avoid l.symm c.symm (Ne.symm neq) a
    exact no (yes _ h u)
  exact fun u _ h _ => required a h u

end Exchange
