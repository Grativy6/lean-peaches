def PerOrder (m t k : Nat) (d : Menu) (h l : Nat) (e : Menu)
    (w r : View) (x y : Bool) :=
  Order (m+1) r ∧ (∀j,j<m+1 → w (r j)=j ∧ r (w j)=j) ∧
  (Survives t k m d r ↔ x=true) ∧ (Survives h l m e r ↔ y=true)

theorem chosen (m t k : Nat) (d : Menu) (h l : Nat) (e : Menu) (w r : View) (x y : Bool)
    (fits : allTests (m+1) (fun j => lower (r j) (m+1))=true)
    (valid : clockOK (m+1) w r=true)
    (old : answer m t k d (Early r)=x) (newer : answer m h l e (Early r)=y) :
    PerOrder m t k d h l e w r x y := by
  have eq : ∀j,j<m+1 → w (r j)=j ∧ r (w j)=j := by
    intro j l
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp ((allTests_iff _ _).mp valid j l)
    exact ⟨of_decide_eq_true a,of_decide_eq_true b⟩
  have ord : Order (m+1) r := by
    refine ⟨fun j l => show r j<m+1 from of_decide_eq_true ((allTests_iff _ _).mp fits j l),?_⟩
    intro i j hi hj p
    exact Eq.trans (eq _ hi).1.symm ((congrArg w p).trans (eq _ hj).1)
  subst x;subst y
  exact ⟨ord,eq,SameScore.decision_law _ _ _ _ _ ord,SameScore.decision_law _ _ _ _ _ ord⟩
