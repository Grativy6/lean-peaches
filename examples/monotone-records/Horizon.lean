import Preview
import Nine

/- Nine's minimal counterexample can force an arbitrarily long wait
   as well. Two equal initial 0s are followed by as many 1s as desired.
   Both tails have length five. Their difference is one delayed flip. -/
namespace Horizon
open Stride Preview Nine

def fast := [false,true,true,true,true]
def slow := [false,false,true,false,true]
def tail (d : Nat) (endbits : List Bool) :=
  false :: (List.replicate (d+1) true ++ endbits)

theorem low {J n} (step : 2 ≤ J) (room : 2*J+5 ≤ n) (d : Nat) :
    start (rail J n) false J false (tail d slow) 0 := by
  rw [tail,List.replicate_succ,List.cons_append]
  have h : (rail J n)[0]? = some false := write (by omega) (by simp [bit] <;> omega)
  refine ⟨stay h,0,stay h,1,?_,wait_here d ?_ ?_⟩
  · exact ⟨by omega,by omega,write (by omega) (by simp [bit]),by simp⟩
  · exact write (by omega) (by simp [bit])
  refine ⟨J+1,?_,2*J+1,?_,2*J+2,?_,2*J+3,?_,2*J+4,?_,True.intro⟩
  all_goals
    refine ⟨by omega,by omega,write (by omega) ?_,by simp⟩
    simp [bit] <;> omega

theorem high {J n} (step : 2 ≤ J) (room : 2*J+5 ≤ n) (d : Nat) :
    start (rail J n) false J false (tail d fast) J := by
  rw [tail,List.replicate_succ,List.cons_append]
  refine ⟨?_,2*J,?_,2*J+2,?_,wait_here d (write (by omega) (by simp [bit])) ?_⟩
  · exact ⟨by omega,by omega,write (by omega) (by simp [bit] <;> omega),by simp⟩
  · exact ⟨by omega,by omega,write (by omega) (by simp [bit] <;> omega),by simp⟩
  · exact ⟨by omega,by omega,write (by omega) (by simp [bit]),by simp⟩
  refine ⟨2*J+3,?_,2*J+4,?_,2*J+4,?_,2*J+4,?_,2*J+4,?_,True.intro⟩
  all_goals
    refine ⟨by omega,by omega,write (by omega) ?_,by simp⟩
    simp [bit] <;> omega

theorem fast_needs_jump {J n x d}
    (p : start (rail J n) false J false (tail d fast) x) : 2 ≤ x := by
  rw [tail,List.replicate_succ,List.cons_append] at p
  obtain ⟨_,i,r,j,m,s⟩ := p
  apply Nat.le_of_not_gt
  intro small
  have l := r.2.1
  have u := m.2.1
  have e := read m.2.2.1
  simp only [bit,decide_eq_true_eq] at e
  refine throughout (P:=fun k => k=1) d ?_ ?_ j (by omega) s
  · intro a b v w
    have lim := w.2.1
    have y := read w.2.2.1
    simp only [bit,decide_eq_true_eq] at y
    omega
  · rintro k g ⟨a,b,c,f,_⟩
    have a0 := b.1
    have a1 := b.2.1
    have c0 := f.1
    have c1 := f.2.1
    have y := read b.2.2.1
    have z := read f.2.2.1
    simp only [bit,decide_eq_true_eq,decide_eq_false_iff_not] at y z
    omega

theorem slow_needs_stay {J n x d}
    (p : start (rail J n) false J false (tail d slow) x) : x < 2 := by
  rw [tail,List.replicate_succ,List.cons_append] at p
  obtain ⟨_,i,r,j,m,s⟩ := p
  apply Nat.lt_of_not_ge
  intro big
  have l := r.1
  have u := m.1
  have e := read m.2.2.1
  simp only [bit,decide_eq_true_eq] at e
  refine throughout (P:=fun k => 2*J+2 ≤ k) d ?_ ?_ j (by omega) s
  · intro a b v w
    exact Nat.le_trans v w.1
  · rintro k g ⟨a,b,c,f,w,p,y,q,t,o,_⟩
    have a0 := b.1
    have c0 := f.1
    have w0 := p.1
    have y0 := q.1
    have t0 := o.1
    have h1 := read f.2.2.1
    have h2 := read p.2.2.1
    have h3 := read q.2.2.1
    have h4 := read o.2.2.1
    simp only [bit,decide_eq_true_eq,decide_eq_false_iff_not] at h1 h2 h3 h4
    omega

theorem clash {J n} (step : 2 ≤ J) (room : 2*J+5 ≤ n) (d : Nat) :
    ¬ knows (rail J n) false J d := by
  refine obstruction (xs:=tail d slow) (ys:=tail d fast) (a:=false)
    ⟨0,low step room d⟩ ⟨J,high step room d⟩ ?_ ?_ ?_
  · cases d with
    | zero => rfl
    | succ d =>
      rw [tail,tail,List.take_succ_cons,List.take_succ_cons,
        same_view (d:=d) (n:=d+1+1) (a:=true) (by omega) slow fast]
  · simp [tail,slow,fast]
  · exact fun _ a b => Nat.not_lt_of_ge (fast_needs_jump b) (slow_needs_stay a)

/-- The worst-case length boundary is unchanged even if the writer
    gets the word length and chooses any finite preview for its track. -/
theorem exact_window (J n : Nat) :
    (∀ L : List Bool, L.length=n → ∃ d, knows L false J d) ↔
    (∀ L : List Bool, L.length=n → causal L false J) := by
  constructor
  · intro all
    apply (exact_region J n).mpr
    by_cases h : J ≤ 1
    · exact Or.inl h
    right
    apply Nat.le_of_not_gt
    intro ne
    obtain ⟨d,r⟩ := all (rail J n) (by simp [rail])
    exact clash (by omega) (by omega) d r
  exact fun g L e => ⟨0,causal_preview (g L e) 0⟩

theorem nine (d : Nat) :
    ¬ knows [false,true,false,false,false,false,true,false,true] false 2 d :=
  clash (J:=2) (n:=9) (by decide) (by decide) d

theorem seventeen (d : Nat) : ¬ knows (rail 6 17) false 6 d :=
  clash (by decide) (by decide) d

end Horizon
