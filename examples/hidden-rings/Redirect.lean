import SplitTree

/- Only redirect mass that changes at the chosen gap. A hold there
   keeps its original weight even if it follows a redirected fork.
   No equality of sibling weights and no least-budget assumption. -/
noncomputable section
namespace Redirect
open GapWord Masks Hidden Finset Pattern Flow SplitTree

variable {n t D : ℕ} {s : Tree} {w : Rates}

/-- At the first fork, only the final-change mass can be transferred. -/
def quota (n : ℕ) (w : Rates) (p : Word) : ℝ :=
  if p.length=n+1 then w (n+2) (n+2) else weight w p

def tree (n : ℕ) (s : Tree) (w : Rates) : Tree :=
  fun p => weight w p + bias n s p * quota n w p

theorem affordable (a : Law w) (n : ℕ) (p : Word) :
    0 ≤ quota n w p ∧ quota n w p ≤ weight w p := by
  unfold quota
  split
  next k =>
    have z : weight w (true::p) = w (n+2) (n+2) := by simp [weight,last,k]
    rw [← z]
    exact ⟨paid a _,by rw [cylinder a p];exact le_add_of_nonneg_left (paid a _)⟩
  exact ⟨paid a _,le_rfl⟩

theorem stable (_h : Split n s) (p : Word) (v : p.length≠n+1) :
    tree n s w p=(1+bias n s p)*weight w p := by
  simp [tree,quota,v,add_mul]

theorem past (h : Split n s) (p : Word) (l : p.length≤n) :
    tree n s w p=weight w p := by simp [tree,before h p l]

theorem after (h : Split n s) {p : Word} (l : n+1 < p.length) (q : Word) :
    bias n s (q++p)=bias n s p := by
  induction q with
  | nil => rfl
  | cons b q ih =>
    have lim : n+1<(q++p).length := by rw [List.length_append]; omega
    simp only [List.cons_append,bias,h.here _ (by omega : (q++p).length ≠ n),lim.ne',
      false_and,ite_false,ih,mul_zero,add_zero]

theorem last_two (h : Split n s) {p : Word} (l : p.length=n) (e : Bool) :
    tree n s w (true::e::p)=(1+(if e then 1 else -1)*s p)*w (n+2) (n+2) := by
  rw [stable h _ (by simp [l])]
  have g : (e::p).length ≠ n := by simp [l]
  rw [bias,h.here _ g,mul_zero,add_zero,next h l]
  simp [weight,last,l]

theorem holds (h : Split n s) {p : Word} (l : p.length=n+1) :
    tree n s w (false::p)=weight w (false::p) := by
  rw [stable h _ (by simp [l]),bias,h.here _ (by omega : p.length≠n)]
  simp [l]

theorem fork (a : Law w) (h : Split n s) (p : Word) :
    tree n s w p=tree n s w (false::p)+tree n s w (true::p) := by
  by_cases b : p.length=n
  · rw [past h p b.le,cylinder a p,tree,tree,next h b,next h b]
    simp only [quota,List.length_cons,b,ite_true,Bool.false_eq_true,ite_false]
    ring
  by_cases c : p.length=n+1
  · rw [holds h c,stable h (true::p) (by simp [c]),tree,bias,h.here _ b]
    have g : weight w (true::p)=w (n+2) (n+2) := by simp [weight,last,c]
    simp only [quota,c,ite_true,Bool.true_eq_false,and_false,ite_false,mul_zero,add_zero]
    rw [cylinder a p,g]
    ring
  rw [stable h _ c,stable h _ (by simpa using b),stable h _ (by simpa using b)]
  simp only [bias,c,false_and,ite_false,h.here p b,mul_zero,add_zero]
  rw [← mul_add,← cylinder a p]

theorem keeps (a : Law w) (h : Split n s) : Shows (tree n s w) w := by
  refine ⟨?_,fork a h,?_⟩
  · intro p
    obtain ⟨f,g⟩ := affordable a n p
    unfold tree
    rcases small h p with z|z|z <;> rw [z] <;> linarith
  intro t r f l
  rw [← (canonical a).totals t r f l]
  have diff : (∑ p ∈ fibre t r f, bias n s p * quota n w p)=0 := by
    calc
      _ = ∑ p ∈ fibre t r f, bias n s p * (if t=n+1 then w (n+2) (n+2) else w t r) := by
        refine sum_congr rfl fun p m => ?_
        obtain ⟨v,g,_⟩ := (member _ _ _ _).mp m
        rw [quota,weight,v,g]
      _ = 0 := by rw [← sum_mul,invisible h _ _ _ l,zero_mul]
  simp only [tree,sum_add_distrib,diff,add_zero]

theorem units (h : Split n s) (a : Units.counted w (n+2) D) :
    Hidden.counted (tree n s w) (n+2) D := by
  obtain ⟨p,c⟩ := canonical_units a
  refine ⟨p,fun u l => ?_⟩
  obtain ⟨m,v⟩ := c u l
  rw [stable h u (by omega),mul_left_comm,v]
  rcases small h u with z|z|z
  · exact ⟨0,by rw [z];ring⟩
  · exact ⟨m,by rw [z];ring⟩
  exact ⟨2*m,by rw [z];push_cast;ring⟩

end Redirect
