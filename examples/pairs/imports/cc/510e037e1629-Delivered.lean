import Fixed27

namespace Window.Rivals

-- Indices are the positive moduli. A blank or an error outside the
-- selected panel represents an unused allowance for that kind of damage.
def pool : List ℕ := List.range' 20 15
def left : List ℕ := [22,23,25,26,27,29,31,32,34]
def right : List ℕ := [23,25,26,27,29,31,32,33,34]
def legal (p : List ℕ) := p ⊆ pool
def keep (p d : List ℕ) := p.filter (fun m => decide (m ∉ d))
def survives (q : List ℕ → Prop) (p : List ℕ) := ∀ b u v, q (keep p [b,u,v])
def paid (p : List ℕ) (x b e : ℕ) (f : ℕ → ℕ) :=
  ∀ m∈p, m≠b → m≠e → f m=shows m x
def decodes (p : List ℕ) :=
  ∀ x y b u v f, permitted x → permitted y → paid p x b u f → paid p y b v f → x=y
def identifies (p : List ℕ) :=
  ∀ x b u v f, permitted x → paid p x b u f → paid p truth b v f → x=truth
def covers (p : List ℕ) := left ⊆ p ∨ right ⊆ p

variable {p d : List ℕ} {x y b u v : ℕ}

theorem witnesses :
    same (keep p [b,u,v]) x y ↔ ∃ f, paid p x b u f ∧ paid p y b v f := by
  constructor
  · intro h
    refine ⟨fun m => if m=u then shows m y else shows m x,?_,?_⟩
    · exact fun _ _ _ ne => ite_eq_right ne
    · intro m hm n r
      dsimp only
      split
      · rfl
      · rename_i a
        exact h m (List.mem_filter.mpr ⟨hm,by simp [n,r,a]⟩)
  · rintro ⟨f,h,l⟩ m hm
    obtain ⟨j,k⟩ := List.mem_filter.mp hm
    simp only [decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false,not_or] at k
    exact (h m j k.1 k.2.1).symm.trans (l m j k.1 k.2.2)

theorem recover (p : List ℕ) : decodes p ↔ survives all_counts p := by
  constructor
  · intro ok b u v x y hx hy h
    obtain ⟨f,l,r⟩ := witnesses.mp h
    exact ok x y b u v f hx hy l r
  · intro ok x y b u v f hx hy a c
    exact ok b u v x y hx hy (witnesses.mpr ⟨f,a,c⟩)

theorem recover_actual (p : List ℕ) : identifies p ↔ survives only p := by
  constructor
  · intro ok b u v x hx h
    obtain ⟨f,l,r⟩ := witnesses.mp h
    exact ok x b u v f hx l r
  · intro ok x b u v f hx a c
    exact ok b u v x hx (witnesses.mpr ⟨f,a,c⟩)

theorem implied (p : List ℕ) : decodes p → identifies p :=
  fun ok _ _ _ _ _ h a b => ok _ _ _ _ _ _ h
    (by unfold permitted truth;decide) a b

theorem legal_pool : valid pool := by
  intro i h
  rw [pool,List.mem_range'] at h
  omega

theorem keep_subset {q : List ℕ} (h : p ⊆ q) (d : List ℕ) : keep p d ⊆ keep q d := by
  intro i a
  obtain ⟨x,y⟩ := List.mem_filter.mp a
  exact List.mem_filter.mpr ⟨h x,y⟩

theorem keep_length (h : p.Nodup) (d : List ℕ) : p.length ≤ (keep p d).length+d.length := by
  have l : p ⊆ keep p d ++ d := by
    intro i hi
    rw [List.mem_append]
    by_cases hd : i ∈ d
    · exact Or.inr hd
    · exact Or.inl (List.mem_filter.mpr ⟨hi,decide_eq_true hd⟩)
  simpa only [List.length_append] using h.length_le_of_subset l

end Window.Rivals
