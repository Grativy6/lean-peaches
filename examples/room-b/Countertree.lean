import ThreePast

/- Verification of all observed cells at all lengths. The proof
   uses a linear combination of balanced exchanges. Nonnegativity
   and indivisibility are checked on the resulting tree itself. -/
noncomputable section
namespace Countertree
open GapWord Pattern Flow Hidden Earned Tilt Exchange ThreePast Finset
variable {w : Rates} {D : ℕ}

theorem transfer (a : optimal w 0 3 D) {p q : Word}
    (l : p.length=q.length) (c : clocks p=clocks q)
    (r : 0<GapWord.last p) (n : 3≤p.length) (s : p.length≤4) :
    Shows (altered w p q) w := by
  refine reads l c a.1.1 fun u e => ?_
  have len : u.length=p.length := by rcases e with rfl|rfl; rfl; exact l.symm
  have pos : 0<GapWord.last u := by
    rcases e with rfl|rfl
    · exact r
    exact r.trans_eq (congrArg Prod.fst c)
  have h := in_range u
  apply mul_left_cancel₀ (Packets.price a).ne'
  simp only [weight,List.length_cons,GapWord.last]
  rw [Copies.table a (by omega) _ (by omega),Copies.table a (by omega) _ le_rfl,
    ite_eq_right pos.ne',ite_eq_right (by omega : u.length+1≠0)]

theorem all_four (a : optimal w 0 3 D) :
    Shows (altered w B C) w ∧ Shows (altered w (true::A) (true::B)) w ∧
    Shows (altered w (true::C) (true::B)) w ∧ Shows (altered w (false::C) (false::B)) w := by
  refine ⟨transfer a rfl rfl ?_ ?_ ?_,transfer a rfl rfl ?_ ?_ ?_,
    transfer a rfl rfl ?_ ?_ ?_,transfer a rfl rfl ?_ ?_ ?_⟩ <;> decide

theorem linear (w : Rates) (u : Word) :
    exampleTree w u =
      (altered w B C u + 2*altered w (true::A) (true::B) u +
        altered w (true::C) (true::B) u + altered w (false::C) (false::B) u -
        3*weight w u) / 2 := by
  unfold exampleTree scale altered
  ring

theorem fork (a : optimal w 0 3 D) (u : Word) :
    exampleTree w u=exampleTree w (false::u)+exampleTree w (true::u) := by
  obtain ⟨i,j,k,m⟩ := all_four a
  rw [linear,linear,linear,i.fork u,j.fork u,k.fork u,m.fork u,cylinder a.1.1 u]
  ring

theorem from_five (a : optimal w 0 3 D) (u : Word) (l : 5≤u.length) :
    0≤exampleTree w u ∧ ∃ j : ℕ, D*exampleTree w u=j := by
  obtain ⟨q,i⟩ := integer u l
  obtain ⟨v,h⟩ := (counted_all a _).2 u rfl
  rw [exampleTree,i]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (paid a.1.1 u),
    q*v,by rw [mul_left_comm,h,Nat.cast_mul]⟩

theorem valid (a : optimal w 0 3 D) : Shows (exampleTree w) w := by
  refine ⟨?_,fork a,?_⟩
  · have base (i : ℕ) (u : Word) (l : 5≤u.length+i) : 0≤exampleTree w u := by
      induction i generalizing u with
      | zero => exact (from_five a u l).1
      | succ i ih =>
        rw [fork a u]
        exact add_nonneg (ih _ (by simp;omega)) (ih _ (by simp;omega))
    exact fun u => base 5 u (by omega)
  intro n r f le
  obtain ⟨i,j,k,m⟩ := all_four a
  simp only [linear,div_eq_mul_inv]
  rw [← sum_mul,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,
    i.totals n r f le,j.totals n r f le,k.totals n r f le,m.totals n r f le,
    (canonical a.1.1).totals n r f le]
  ring

theorem whole (a : optimal w 0 3 D) (n : ℕ) : Hidden.counted (exampleTree w) n D := by
  refine Coverage.earlier (valid a) (show n≤n+5 by omega)
    ⟨(Report.bridge.mp a.1).2.1.1,fun u h => (from_five a u (by omega)).2⟩

end Countertree
