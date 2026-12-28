import Cheap16
namespace Window.Cuts

variable {p : Tariff} {v i j k : ℕ} {zs : Sheet}

def tied (p : Tariff) (v : ℕ) := 4*bill p b4=v ∧ 4*bill p c4=v

theorem unequal (h : distinct p) :
    bill p a4≠bill p b4 ∧ bill p a4≠bill p c4 := by
  have a := h.2 64 33 (by decide) (by decide)
  have b := h.2 1 32 (by decide) (by decide)
  simp only [a4,b4,c4,Mixed.ordinary,Mixed.inward,Mixed.reflected,bill,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  change p 1+(p 16+(p 49+(p 64+0))) ≠ p 1+(p 16+(p 49+(p 33+0))) ∧
    p 1+(p 16+(p 49+(p 64+0))) ≠ p 64+(p 49+(p 16+(p 32+0)))
  omega

theorem spare_info {x : ℕ} (m : x∈posts) : x≤65 ∧ x≠32 ∧ x≠33 := by
  simp only [posts,List.mem_filter,List.mem_range,decide_eq_true_eq] at m
  omega

theorem split_cost (p : Tariff) (x : ℕ) :
    bill p (block x)=p 1+p 64+2*p 16+2*p 49+p (tip x)+p x := by
  change p 1+(p 64+(p 16+(p 16+(p 49+(p 49+(p (tip x)+(p x+0)))))))=_
  omega

theorem clash {x : ℕ} (h : distinct p) (t : tied p v) (m : x∈posts) :
    2*bill p (block x)≠v := by
  obtain ⟨l,u,w⟩ := spare_info m
  have e := h.2 x 32 l (by decide)
  have f := h.2 x 33 l (by decide)
  change 4*(p 1+(p 16+(p 49+(p 33+0))))=v ∧
    4*(p 64+(p 49+(p 16+(p 32+0))))=v at t
  rw [split_cost,tip]
  split <;> omega

theorem single_four (h : distinct p) (nt : ¬tied p v) :
    ∃ f, (4*bill p a4=v → a4=f) ∧ (4*bill p b4=v → b4=f) ∧ (4*bill p c4=v → c4=f) := by
  obtain ⟨u,w⟩ := unequal h
  unfold tied at nt
  by_cases first : 4*bill p a4=v
  · exact ⟨a4,fun _ => rfl,fun _ => by omega,fun _ => by omega⟩
  by_cases second : 4*bill p b4=v
  · exact ⟨b4,fun _ => by omega,fun _ => rfl,fun _ => by omega⟩
  · exact ⟨c4,fun _ => by omega,fun _ => by omega,fun _ => rfl⟩

theorem one_tip (h : distinct p) (v z : ℕ) :
    ∃ y,∀ x∈posts,2*bill p (block x)=v → tip x=z → x=y := by
  by_cases e : ∃ y∈posts,2*bill p (block y)=v ∧ tip y=z
  · obtain ⟨y,u,a,b⟩ := e
    refine ⟨y,?_⟩
    intro x m fee c
    rw [split_cost,b] at a
    rw [split_cost,c] at fee
    exact h.2 _ _ (spare_info m).1 (spare_info u).1 (by omega)
  · exact ⟨0,fun x m fee c => (e ⟨x,m,fee,c⟩).elim⟩

theorem two_choices (h : distinct p) (v : ℕ) :
    ∃ x y, ∀ z∈posts,2*bill p (block z)=v → z=x ∨ z=y := by
  obtain ⟨x,a⟩ := one_tip h v 32
  obtain ⟨y,b⟩ := one_tip h v 33
  refine ⟨x,y,?_⟩
  intro z m e
  by_cases r : z<32
  · exact Or.inl (a z m e (by simp [tip,r]))
  · exact Or.inr (b z m e (by simp [tip,r]))
end Window.Cuts
