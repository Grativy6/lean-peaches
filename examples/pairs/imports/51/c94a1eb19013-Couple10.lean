import Scale10
namespace Window.Digit
open Finset Seven BinarySlices.Ticket

def trio (q : ℕ) (xs : List ℕ) (x y z : ℕ) :=
    apart q xs x y ∧ apart q xs x z ∧ apart q xs y z
def blocks (q a b c d r s : ℕ) :=
    let xs := [0,a,c,r,s,b,d]
    trio q xs c (a+r) (b+s) ∧ trio q xs a (c+s) (d+r)

variable {q a b c d r s u v : ℕ} {xs ys : List ℕ} {w : Weights}

theorem avail {i j : Model} (e : i≠j) {h : ℕ} (ok : passes q w h)
    (mem : ∀ x∈xs, ∃ k<10,w k=x) :
    apart q xs (amount w h i) (amount w h j) := by
  intro x p y t
  obtain ⟨k,f,rfl⟩ := mem x p
  obtain ⟨l,g,rfl⟩ := mem y t
  exact fun eq => e (ok _ _ _ _ f g eq)

theorem stage {h : ℕ} (ok : passes q w h)
    (mem : ∀ x∈xs, ∃ k<10,w k=x) :
    trio q xs (amount w h 0) (amount w h 1) (amount w h 2) :=
  ⟨avail (by decide) ok mem,avail (by decide) ok mem,avail (by decide) ok mem⟩

theorem first_mem (e : w 1=0) : ∀ x∈[0,w 2,w 8,w 7,w 5,w 4,w 6], ∃ k<10,w k=x := by
    intro x t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,by decide,e⟩
    all_goals first | exact ⟨2,by decide,rfl⟩ | exact ⟨4,by decide,rfl⟩ |
      exact ⟨8,by decide,rfl⟩ | exact ⟨6,by decide,rfl⟩ | exact ⟨7,by decide,rfl⟩ | exact ⟨5,by decide,rfl⟩

theorem second_mem (e : w 1=0) : ∀ x∈[0,w 4,w 6,w 3,w 9,w 8,w 2], ∃ k<10,w k=x := by
    intro x t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,by decide,e⟩
    all_goals first | exact ⟨2,by decide,rfl⟩ | exact ⟨4,by decide,rfl⟩ |
      exact ⟨8,by decide,rfl⟩ | exact ⟨6,by decide,rfl⟩ | exact ⟨3,by decide,rfl⟩ | exact ⟨9,by decide,rfl⟩

theorem restrict {i j : ℕ} (h : apart q xs i j) (e : ys ⊆ xs) : apart q ys i j :=
  fun _ x _ y => h _ (e x) _ (e y)

theorem survives (h : blocks q a b c d r s) :
    stepR q a c r=true ∧ stepS q a c r s=true ∧ stepB q a c r s b=true ∧ stepD q a c r s b d=true := by
  have x : [0,a,c,r] ⊆ [0,a,c,r,s,b,d] := by simp
  have y : [0,a,c,r,s] ⊆ [0,a,c,r,s,b,d] := by simp
  have z : [0,a,c,r,s,b] ⊆ [0,a,c,r,s,b,d] := by simp
  obtain ⟨⟨f,g,j⟩,p,m,n⟩ := h
  exact ⟨pair_ok (restrict f x), Bool.and_eq_true_iff.mpr ⟨pair_ok (restrict f y),pair_ok (restrict p y)⟩,
    Bool.and_eq_true_iff.mpr ⟨triple_ok (restrict f z) (restrict g z) (restrict j z),pair_ok (restrict p z)⟩,
    Bool.and_eq_true_iff.mpr ⟨triple_ok f g j,triple_ok p m n⟩⟩

theorem detected_on (p : passes q w 2) (r : passes q w 4) (s : passes q w 8)
    (need : 19≤q → passes q w 6) (e : w 1=0) (cap : ∀ k,w k<q) : attempt q (w 2)=true := by
  have x := stage p (first_mem e)
  have y := stage s (first_mem e)
  have z := stage r (second_mem e)
  norm_num [amount,e] at x y z
  obtain ⟨xr,xs,xb,xd⟩ := survives
    (show blocks q (w 2) (w 4) (w 8) (w 6) (w 7) (w 5) from ⟨x,y⟩)
  have yu : stepR q (w 4) (w 6) (w 3)=true := pair_ok (restrict z.1 (by simp))
  have endok : finalStep q (w 2) (w 4) (w 8) (w 6) (w 3) (w 9)=true := by
    unfold finalStep
    split
    · exact triple_ok z.1 z.2.1 z.2.2
    · have a := stage (need (by omega)) (second_mem e)
      norm_num [amount,e] at a
      obtain ⟨_,u,_,v⟩ := survives
        (show blocks q (w 4) (w 8) (w 6) (w 2) (w 3) (w 9) from ⟨z,a⟩)
      exact Bool.and_eq_true_iff.mpr ⟨u,v⟩
  have l (k : ℕ) := List.mem_range.mpr (cap k)
  have h : otherPair q (w 2) (w 4) (w 8) (w 6)=true := by
    exact List.any_eq_true.mpr ⟨_,l 3,Bool.and_eq_true_iff.mpr ⟨yu,
      List.any_eq_true.mpr ⟨_,l 9,endok⟩⟩⟩
  exact List.any_eq_true.mpr ⟨_,l 8,List.any_eq_true.mpr ⟨_,l 7,
    Bool.and_eq_true_iff.mpr ⟨xr,List.any_eq_true.mpr ⟨_,l 5,
      Bool.and_eq_true_iff.mpr ⟨xs,List.any_eq_true.mpr ⟨_,l 4,
        Bool.and_eq_true_iff.mpr ⟨xb,List.any_eq_true.mpr ⟨_,l 6,
          Bool.and_eq_true_iff.mpr ⟨xd,h⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem detected (ok : safe q w) (e : w 1=0) (cap : ∀ k,w k<q) : attempt q (w 2)=true :=
  detected_on (ok 2 (by unfold phase;decide)) (ok 4 (by unfold phase;decide))
    (ok 8 (by unfold phase;decide)) (fun _ => ok 6 (by unfold phase;decide)) e cap

end Window.Digit
