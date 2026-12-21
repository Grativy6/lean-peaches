import WindowDeal
import HiddenPolicy

/- If transfers balance inside each recording through gap n, the
   observer sees exactly the same distribution of *entire recordings*
   of any finite length, even far beyond the chosen final gap. -/
noncomputable section
namespace Movie
open GapWord Hidden Pattern Finset Masks SplitTree Redirect Watch WindowPeriod
open Actual HiddenPolicy Continuations TwoEnds
variable {n k D : ℕ} {s : Tree} {w : Rates}

def balanced (n k : ℕ) (s : Tree) :=
  ∀ d, (∑ p ∈ block n k d, s p)=0

theorem raw (h : Split n s) (z : balanced n k s) (r f : ℕ) (u : Word) :
    (∑ p ∈ fibre k r f, s (u++p))=0 := by
  by_cases t : u.length+k=n
  · have g := z (u,r,f)
    rw [block_eq t,sum_image] at g
    · exact g
    exact fun _ _ _ _ e => List.append_cancel_left e
  exact sum_eq_zero (fun p m =>
    h.here _ (by rw [List.length_append,((member _ _ _ _).mp m).1];exact t))

theorem net (h : Split n s) (l : k≤n) (z : balanced n k s) (r f : ℕ) (u : Word) :
    (∑ p ∈ fibre k r f, bias n s (u++p))=0 := by
  induction u with
  | nil => exact sum_eq_zero fun p m => before h p (((member _ _ _ _).mp m).1.le.trans l)
  | cons b u ih =>
    simp only [List.cons_append,bias,sum_add_distrib,← mul_sum,raw h z,mul_zero,add_zero]
    have sz (p : Word) (m : p∈fibre k r f) : (u++p).length=u.length+k := by
      rw [List.length_append,((member _ _ _ _).mp m).1]
    by_cases c : u.length+k=n+1 ∧ b=false
    · exact sum_eq_zero fun p m => ite_eq_left ⟨(sz p m).trans c.1,c.2⟩
    exact (sum_congr rfl fun p m => ite_eq_right (by rwa [sz p m])).trans ih

theorem same (h : Split n s) (l : k≤n) (z : balanced n k s) (w : Rates) :
    watches k (tree n s w) w := by
  intro u r f
  by_cases e : fibre k r f=∅
  · rw [e,sum_empty,sum_empty]
  obtain ⟨p,a⟩ := ne_empty_iff_nonempty.mp e
  obtain ⟨i,j,b⟩ := (member _ _ _ _).mp a
  have eq (q : Word) (m : q∈fibre k r f) :
      quota n w (u++q)=quota n w (u++p) := by
    obtain ⟨t,d,g⟩ := (member _ _ _ _).mp m
    have link : clocks q=clocks p := by rw [clocks,clocks,j,b,d,g]
    have y : last (u++q)=last (u++p) := congrArg Prod.fst (extend (t.trans i.symm) link u)
    rw [quota,quota,weight,weight,y,List.length_append,List.length_append,t,i]
  have g : (∑ q ∈ fibre k r f, bias n s (u++q)*quota n w (u++q)) =
      ∑ q ∈ fibre k r f, bias n s (u++q)*quota n w (u++p) :=
    sum_congr rfl fun q m => by rw [eq q m]
  simp only [tree,sum_add_distrib,g,← sum_mul,net h l z,zero_mul,add_zero]

theorem avoids (h : Split n s)
    (avoid : ∀ {p : Word} {e}, p.length=n → Partners.repeated n e p →
       s p=if e then -1 else 1) (w : Rates) : reads (n+2) (tree n s w) := by
  apply freedom.mpr
  intro x root live
  by_contra cycle
  let e := x (Fin.succ (0 : Fin (n+1)))
  let p := List.ofFn fun i : Fin n => x i.succ.succ
  have len : p.length=n := List.length_ofFn
  have exact_word : List.ofFn x=true::e::p := by rw [List.ofFn_succ,root.1,List.ofFn_succ]
  have wrap : SwapBits.wrap n e p=x := by rw [SwapBits.wrap,← exact_word,unpack]
  have deny : Partners.repeated n e p := by rw [Partners.repeated,wrap]; exact ⟨root,cycle⟩
  rw [exact_word,last_two h len,avoid len deny] at live
  have cancel (b : Bool) : (1+(if b then (1:ℝ) else -1)*(if b then -1 else 1))=0 := by
    cases b <;> norm_num
  rw [cancel,zero_mul] at live
  exact lt_irrefl _ live

theorem arrange (l : k≤n) (g : late (n+2) k) (odd : (n+2)%2=1)
    (a : present w (n+1) D) :
    ∃ μ, compatible n w (n+1) D μ ∧ reads (n+2) μ ∧ watches k μ w ∧
      (∀ p : Word, p.length≤n → μ p=weight w p) ∧
      (∀ p : Word, p.length=n+1 → μ (false::p)=weight w (false::p)) := by
  have h := WindowDeal.sound l g odd
  exact ⟨_,⟨keeps a.1 h,Redirect.units h a.2.1,split_works h a.2.2.2⟩,
    avoids h (WindowDeal.reject l g odd) w,same h l (WindowDeal.even l g odd) w,
    past h,fun _ c => holds h c⟩

end Movie
