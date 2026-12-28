import Winning16
namespace Window.Cuts

-- Simultaneously cheap blocks under unequal prices.
def compatible (i j k : ℕ) (zs : Sheet) :=
  (i=0 ∨ (j=0 ∧ k=0)) ∧ (j=0 ∨ k=0 ∨ zs=[]) ∧
  ∀ x∈zs,∀ y∈zs, tip x=tip y → x=y

theorem consistent (p : Tariff) (v i j k : ℕ) (zs : Sheet)
    (h : distinct p) (g : regular i j k zs)
    (m : winner p v (pieces i j k zs)) : compatible i j k zs := by
  obtain ⟨a,b,c,e⟩ := paid_if (quote ((price _ _).mp m.2.2)) g m.2.1
  obtain ⟨u,w⟩ := unequal h
  refine ⟨by omega,?_,?_⟩
  · by_cases l : j=0
    · exact Or.inl l
    by_cases r : k=0
    · exact Or.inr (Or.inl r)
    right; right
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun x t => clash h ⟨b.resolve_left l,c.resolve_left r⟩ (g.1 x t) (e x t)
  · intro x hx y hy eq
    have a0 := e x hx
    have a1 := e y hy
    rw [split_cost,eq] at a0
    rw [split_cost] at a1
    exact h.2 x y (spare_info (g.1 x hx)).1 (spare_info (g.1 y hy)).1 (by omega)

end Window.Cuts
