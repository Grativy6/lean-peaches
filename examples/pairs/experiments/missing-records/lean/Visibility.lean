import Ranks
namespace Clock
variable {n w d x i : Nat} {a b : State}

theorem equalRanks (pw : 0<w) (pa : proper n w a) (pb : proper n w b)
    (ra : room n w a) (same : agree n w true d a b) : capped n d a b := by
  cases d with
  | zero => exact fun _ _ => by simp
  | succ d =>
    have rb := retainRoom (b:=b) ra (fun j hj => (same j hj).1.mp)
    intro j hj
    have l := due pw pa ra pb.1 same hj
    have r := due pw pb rb pa.1 (reverse same) hj
    omega

theorem seeFresh (pw : 0<w) (pa : proper n w a) (pb : proper n w b)
    (ra : room n w a) (same : agree n w true d a b)
    (seen : visible n w d a) (hx : x<n) (new : a x=w+1) : b x=w+1 := by
  obtain ⟨i,hi,live,old,near⟩ := seen
  cases d with
  | zero => omega
  | succ d =>
    have caps := equalRanks pw pa pb ra same
    have iEq := caps i hi
    have xEq := caps x hx
    have bx := pb.1 x hx
    by_cases newer : b x=w+1
    · exact newer
    have ne : i≠x := by intro eq;subst i;omega
    have next := (same x hx).2 (by omega)
    have still : room n w (step true w a x) := by
      apply retainRoom ra
      intro y hy ay
      have by' := (same y hy).1.mp ay
      have go := stays (a:=b) (x:=x) pw (by omega) (by omega) by'
      cases d with
      | zero => omega
      | succ d => exact (next y hy).1.mpr go
    have l := due pw (step_proper pa hx (by omega)) still (step_fit pb.1 x) next hi
    have drop : step true w a x i=a i-1 := by
      simp [step,fade,ne,new,show a i≠w+1 by omega];omega
    have hold : step true w b x i=b i := by
      simp [step,fade,ne,show b x≤w by omega,show b i≤b x by omega]
    rw [drop,hold] at l
    omega

theorem visibleBoth (caps : capped n d a b) (seen : visible n w d a) : visible n w d b := by
  obtain ⟨i,hi,u,v,l⟩ := seen
  have := caps i hi
  exact ⟨i,hi,by omega,by omega,by omega⟩

theorem necessary (pw : 0<w) (pa : proper n w a) (pb : proper n w b)
    (ra : room n w a) (same : agree n w true d a b) : matchView n w d a b := by
  have caps := equalRanks pw pa pb ra same
  refine ⟨caps,?_⟩
  intro seen x hx
  have rb : room n w b := by
    cases d with
    | zero => obtain ⟨_,_,_,_,h⟩ := seen;omega
    | succ d => exact retainRoom ra (fun i hi => (same i hi).1.mp)
  exact ⟨seeFresh pw pa pb ra same seen hx,
    seeFresh pw pb pa rb (reverse same) (visibleBoth caps seen) hx⟩

theorem unseenStep (w : Nat) (a : State) (x i : Nat) (fit : a i≤w+1) :
    step true w a x i=w+1 ↔ i≠x ∧ a i=w+1 := by
  by_cases e : i=x
  · simp [step,e]
  · simp only [step,e,↓reduceIte,fade,true_and]
    split <;> first | omega | split <;> omega

theorem behind (x : Nat) (fa : fit n w a) (h : visible n w d (step true w a x)) :
    w<d ∨ visible n w (d+1) a := by
  obtain ⟨i,hi,live,old,near⟩ := h
  by_cases e : i=x
  · simp [step,e] at near; exact Or.inl near
  · have := fa _ hi
    have almost := slow (w:=w) (a:=a) e
    have notFresh : a i≠w+1 := by
      intro bad
      have := (unseenStep w a x i (fa _ hi)).mpr ⟨e,bad⟩;omega
    have exists' : 0<a i := by
      simp only [step,e,↓reduceIte,fade,true_and] at live
      split at live <;> first | omega | split at live <;> omega
    exact Or.inr ⟨i,hi,exists',by omega,by omega⟩

theorem nextView (fa : fit n w a) (fb : fit n w b) (view : matchView n w (d+1) a b)
    (hx : x<n) : matchView n w d (step true w a x) (step true w b x) := by
  obtain ⟨caps,types'⟩ := view
  constructor
  · intro i hi
    by_cases e : i=x
    · simp [step,e]
    have now := caps i hi
    have here := caps x hx
    have u := fa _ hi
    have v := fb _ hi
    by_cases early : a i≤d
    · have same : b i=a i := by omega
      by_cases live : 0<a i ∧ a i≤w
      · have fresh := types' ⟨i,hi,live.1,live.2,by omega⟩ x hx
        have fx := fa _ hx
        have gx := fb _ hx
        have condition : (a x≤w ∧ a i≤a x) ↔ (b x≤w ∧ a i≤b x) := by omega
        simp only [step,fade,e,same,true_and,↓reduceIte,condition]
      · have inv : ∀ q, fade true w q (a i)=a i := by
          intro q
          unfold fade
          split <;> first | omega | split <;> omega
        simp [step,e,same,inv]
    · have ha := slow (a:=a) (w:=w) e
      have hb := slow (a:=b) (w:=w) e
      omega
  · intro obs i hi
    rw [unseenStep w a x i (fa _ hi),unseenStep w b x i (fb _ hi)]
    rcases behind x fa obs with large|seen
    · have := caps _ hi
      have u := fa _ hi
      have v := fb _ hi
      omega
    · rw [types' seen i hi]

theorem sufficient (fa : fit n w a) (fb : fit n w b) (view : matchView n w d a b) :
    agree n w true d a b := by
  induction d generalizing a b with
  | zero => trivial
  | succ d ih =>
    intro x hx
    have := view.1 x hx
    exact ⟨by omega,fun _ => ih (step_fit fa _) (step_fit fb _) (nextView fa fb view hx)⟩

theorem ranks (pw : 0<w) (pa : proper n w a) (pb : proper n w b)
    (ra : room n w a) : agree n w true d a b ↔ matchView n w d a b :=
  ⟨necessary pw pa pb ra,sufficient pa.1 pb.1⟩

-- With no unseen ID on either side there can be no fresh eviction.
theorem saturated (pw : 0<w) (closed : ∀ i, i<n → (0<a i ↔ 0<b i))
    (ca : ∀ i, i<n → a i≤w) (cb : ∀ i, i<n → b i≤w) :
    agree n w true d a b := by
  have unchanged : ∀ z : State, (∀ i, i<n → z i≤w) → ∀ y, y<n → 0<z y →
      ∀ i, i<n → ((0<step true w z y i ↔ 0<z i) ∧ step true w z y i≤w) := by
    intro z c y hy go i hi
    have u := c i hi
    have v := c y hy
    by_cases eq : i=y
    · subst i;simp [step,go,pw]
    · simp only [step,fade,true_and,eq,↓reduceIte]
      split <;> first | omega | split <;> omega
  induction d generalizing a b with
  | zero => trivial
  | succ d ih =>
    intro x hx
    refine ⟨closed x hx,?_⟩
    intro go
    have l := unchanged a ca x hx go
    have r := unchanged b cb x hx ((closed x hx).mp go)
    exact ih (fun j hj => (l j hj).1.trans ((closed j hj).trans (r j hj).1.symm))
      (fun j hj => (l j hj).2) (fun j hj => (r j hj).2)
end Clock
