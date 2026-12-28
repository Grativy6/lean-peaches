import Eight16
namespace Window.Cuts

def possible (xs : Sheet) := ∃ p, distinct p ∧ lone p xs
def sameKey (xs : Sheet) := ∃ ys∈pool, xs.Perm ys

variable {p : Tariff} {v i j k : ℕ} {ts xs : Sheet}

theorem attained (h : lone p xs) : sameKey xs := by
  obtain ⟨⟨s,_,l⟩,one⟩ := h
  by_contra no
  have tight : pureFloor p (bill p xs+1) := by
    intro ys m
    have b := l ys (pure_small _ m)
    have ne : bill p ys≠bill p xs :=
      fun e => no ⟨_,m,(one ys ⟨pure_small _ m,e,l⟩).symm⟩
    omega
  have bad := (price _ _).mpr tight xs s
  omega

theorem change_prices {f : Tariff} {w : ℕ}
    (h : ∀ xs∈pool, bill p xs=v → bill f xs=w)
    (u : ∀ x∈ts,x∈posts) (e : paid p v i j k ts) : paid f w i j k ts := by
  have repeat_price (block4 : Sheet) (m : Mixed.times block4 4 ∈ pool)
      (x : 4*bill p block4=v) : 4*bill f block4=w := by
    rw [←scale]
    apply h _ m
    rwa [scale]
  obtain ⟨a0,b0,c0,d⟩ := e
  refine ⟨a0.imp_right (repeat_price a4 (by change a∈pool;simp [pool])),
    b0.imp_right (repeat_price b4 (by change b∈pool;simp [pool])),
    c0.imp_right (repeat_price c4 (by change c∈pool;simp [pool])),?_⟩
  intro x m
  have r : repeated x∈pool := List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x,u x m,rfl⟩))
  rw [two_mul,←add]
  exact h (repeated x) r (by rw [repeated,add,←two_mul,d x m])

theorem forced (h : ∀ ys∈pool,bill p ys=v → ys.Perm xs) (zs : Sheet)
    (win : winner p v zs) : zs.Perm xs := by
  obtain ⟨s,e,l⟩ := win
  rcases (catalogue _).mpr s with ⟨i,j,k,ts,g,u⟩|u|u <;> rw [rearrange _ u] at e
  · have z := paid_if (quote ((price _ _).mp l)) g e
    apply same_bills
    intro f
    rw [rearrange _ u]
    exact all_paid g (change_prices (fun ys m t => rearrange f (h ys m t)) g.1 z)
  · exact u.trans (h _ (by simp [pool]) e)
  · exact u.trans (h _ (by simp [pool]) e)

def best (p : Tariff) (xs : Sheet) :=
  pool.all (fun ys => decide (ys=xs ∨ bill p xs < bill p ys))
def proofAt (p : Tariff) (xs : Sheet) := checkRate p && best p xs

theorem earn (m : xs∈pool) (h : proofAt p xs=true) : possible xs := by
  obtain ⟨a,l⟩ := Bool.and_eq_true_iff.mp h
  have u (ys : Sheet) (n : ys∈pool) : ys=xs ∨ bill p xs<bill p ys :=
    of_decide_eq_true (List.all_eq_true.mp l ys n)
  refine ⟨p,rate_sound a,⟨pure_small _ m,rfl,(price _ _).mpr ?_⟩,forced ?_⟩
  · intro ys n
    rcases u ys n with rfl|less <;> omega
  · intro ys n cost
    exact (u ys n).elim (fun eq => eq ▸ .refl _) (fun _ => by omega)

theorem extend (ys : Sheet) (perm : xs.Perm ys) (h : possible ys) : possible xs := by
  obtain ⟨p,d,⟨s,_,l⟩,f⟩ := h
  have sx : small xs := by
    rw [small,←threshold,decodes,←Ladder.six_visits.2,Multiset.coe_eq_coe.mpr perm,
      Ladder.six_visits.2]
    exact ⟨(threshold ys).mpr s.1,s.2⟩
  refine ⟨p,d,?_⟩
  rw [lone,rearrange p perm]
  exact ⟨⟨sx,rearrange _ perm,l⟩,fun z u => (f z u).trans perm.symm⟩

end Window.Cuts
