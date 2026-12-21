import Together

/- The first-step condition matters. For three recorded gaps,
   a witness falsifies the simultaneous conclusion at count two.
   The names A, B, C denote CCH, HCC and CHC in time order. -/
noncomputable section
namespace ThreePast
open GapWord Pattern Flow Hidden Earned Tilt Finset
variable {w : Rates} {D : ℕ}

def A : Word := [false,true,true]
def B : Word := [true,true,false]
def C : Word := [true,false,true]

def scale (u : Word) :=
  1 + (bias B C u + 2*bias (true::A) (true::B) u +
    bias (true::C) (true::B) u + bias (false::C) (false::B) u)/2

def exampleTree (w : Rates) : Tree := fun u => scale u * weight w u

theorem initial (u : Word) (l : u.length≤3) : scale u=1 := by
  rw [scale,untouched B C rfl u l,
    untouched (true::A) (true::B) rfl u (l.trans (show 3≤4 by decide)),
    untouched (true::C) (true::B) rfl u (l.trans (show 3≤4 by decide)),
    untouched (false::C) (false::B) rfl u (l.trans (show 3≤4 by decide))]
  norm_num

theorem step (u : Word) (e : Bool) (l : 4<u.length) : scale (e::u)=scale u := by
  have no (v : Word) (s : v.length≤4) : spike v u=0 := by
    have h : u ≠ v := fun g => by rw [g] at l; omega
    simp [spike,h]
  simp only [scale,bias,no B (by decide),no C (by decide),no (true::A) (by decide),
    no (true::B) (by decide),no (true::C) (by decide),no (false::C) (by decide),
    no (false::B) (by decide),sub_self,mul_zero,add_zero]

theorem choices (u : Word) (l : u.length=5) :
    scale u=0 ∨ scale u=1 ∨ scale u=2 ∨ scale u=3 := by
  rcases u with _|⟨d,_|⟨e,p⟩⟩
  · simp at l
  · simp at l
  simp only [List.length_cons,Nat.succ.injEq] at l
  have same (q : Word) (k : q.length=3) : spike q (e::p)=0 := by
    have a : e::p≠q := fun x => by have := congrArg List.length x;simp [l,k] at this
    simp [spike,a]
  have edge (b : Bool) (q : Word) : spike (b::q) (e::p) =
      if e=b ∧ p=q then 1 else 0 := by simp [spike]
  have old (b : Bool) (q t : Word) (x : q.length=3) (y : t.length=3) :
      bias (b::q) (b::t) (e::p)=0 := by
    exact untouched _ _ (by simp [x,y]) _ (by simp [l,x])
  rw [scale,bias,bias,untouched B C rfl p l.le,
    same B rfl,same C rfl,bias,old true A B rfl rfl,bias,old true C B rfl rfl,
    bias,old false C B rfl rfl]
  simp only [edge]
  by_cases small : p=A
  · subst p; cases d <;> cases e <;> norm_num [A,B,C,sign,spike]
  by_cases mid : p=B
  · subst p; cases d <;> cases e <;> norm_num [A,B,C,sign,spike]
  by_cases big : p=C
  · subst p; cases d <;> cases e <;> norm_num [A,B,C,sign,spike]
  simp [spike,small,mid,big]

theorem integer (u : Word) (l : 5≤u.length) : ∃ j : ℕ, scale u=j := by
  induction u with
  | nil => simp at l
  | cons e u ih =>
    rcases eq_or_lt_of_le l with s|s
    · rcases choices _ s.symm with q|q|q|q
      · exact ⟨0,by rw [q];norm_num⟩
      · exact ⟨1,by rw [q];norm_num⟩
      · exact ⟨2,by rw [q];norm_num⟩
      · exact ⟨3,by rw [q];norm_num⟩
    have le : 5≤u.length := Nat.le_of_lt_succ s
    rw [step u e le]
    exact ih le

end ThreePast
