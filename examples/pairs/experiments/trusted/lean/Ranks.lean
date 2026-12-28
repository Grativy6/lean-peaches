import Turns
namespace Clock

-- Distinct-ID ages are ranks. Two live IDs never have the same rank.
def proper (n w : Nat) (a : State) := fit n w a ∧
  ∀ i j, i<n → j<n → 0<a i → a i≤w → a i=a j → i=j

-- More than w nonclosed IDs. Equivalently they cannot all receive
-- different numbers in 1..w. The latter formulation needs no counting API.
def room (n w : Nat) (a : State) :=
  ∀ f : State, (∀ i, i<n → 0<a i → 0<f i ∧ f i≤w) →
   ∃ i j, i<n ∧ j<n ∧ 0<a i ∧ 0<a j ∧ f i=f j ∧ i≠j

def visible (n w d : Nat) (a : State) :=
  ∃ i, i<n ∧ 0<a i ∧ a i≤w ∧ a i<d
def types (n w : Nat) (a b : State) :=
  ∀ i, i<n → (a i=w+1 ↔ b i=w+1)
def matchView (n w d : Nat) (a b : State) :=
  capped n d a b ∧ (visible n w d a → types n w a b)

variable {n w d i x : Nat} {a b : State}

theorem step_proper (ok : proper n w a) (hx : x<n) (go : 0<a x) :
    proper n w (step true w a x) := by
  refine ⟨step_fit ok.1 _,?_⟩
  intro j k hj hk pos small eq
  have t := ok.1 x hx
  have desc : ∀ z, z<n → z≠x → 0<step true w a x z → step true w a x z≤w →
      0<a z ∧ a z≤w ∧ step true w a x z<w ∧
      ((a z<a x ∧ a x≤w ∧ step true w a x z=a z) ∨
       ((a x<a z ∨ w<a x) ∧ step true w a x z+1=a z)) := by
    intro z hz ne p lim
    have f := ok.1 z hz
    have zi := ok.2 z x hz hx
    simp only [step,ne,↓reduceIte,fade,true_and] at p lim ⊢
    have diff : (0<a z ∧ a z≤w) → a z≠a x := fun h eq => ne (zi h.1 h.2 eq)
    by_cases u : a z=w+1
    · simp only [u,↓reduceIte] at lim;omega
    · have notEq : a z≠a x := fun eq => diff (by omega) eq
      by_cases v : a x≤w ∧ a z≤a x <;> simp only [u,v,and_true,↓reduceIte] at p lim ⊢ <;> omega
  have top : step true w a x x=w := by simp [step]
  by_cases je : j=x
  · by_cases ke : k=x
    · exact je.trans ke.symm
    · have := desc k hk ke (by omega) (by omega)
      rw [je,top] at eq;omega
  · have u := desc j hj je pos small
    by_cases ke : k=x
    · rw [ke,top] at eq;omega
    · have v := desc k hk ke (by omega) (by omega)
      exact ok.2 j k hj hk u.1 u.2.1 (by omega)

theorem retainRoom (ra : room n w a) (more : ∀ x, x<n → 0<a x → 0<b x) :
    room n w b := by
  intro f fit
  obtain ⟨u,v,hu,hv,pu,pv,e,ne⟩ := ra f fun j hj p => fit _ hj (more j hj p)
  exact ⟨u,v,hu,hv,more u hu pu,more v hv pv,e,ne⟩

theorem unused (ok : proper n w a) (ra : room n w a) :
    ∃ x, x<n ∧ a x=w+1 := by
  apply Classical.byContradiction
  intro no
  have bound : ∀ i, i<n → 0<a i → 0<a i ∧ a i≤w := by
    intro i hi p
    have ne : a i≠w+1 := fun e => no ⟨i,hi,e⟩
    have := ok.1 _ hi
    omega
  obtain ⟨i,j,hi,hj,pi,_,e,ne⟩ := ra a bound
  exact ne (ok.2 i j hi hj pi (bound _ hi pi).2 e)

theorem stays (pw : 0<w) (h : 0<a x) (v : a x≤w) (u : 0<a i) :
    0<step true w a x i := by
  simp only [step,fade,true_and]
  split <;> first | omega | split <;> first | omega | split <;> omega

theorem slow (ne : i≠x) : a i≤step true w a x i+1 := by
  simp only [step,fade,true_and,ne,↓reduceIte]
  split <;> first | omega | split <;> omega

-- Move one rank closer to expiry. If possible touch an older live ID.
-- Only a fresh ID can be needed at the oldest live position.
theorem advance (pw : 0<w) (ok : proper n w a) (ra : room n w a)
    (hi : i<n) (alive : 0<a i) (live : a i≤w) :
    ∃ x, x<n ∧ 0<a x ∧ i≠x ∧ step true w a x i+1=a i ∧
       (1<a i → room n w (step true w a x)) := by
  by_cases older : ∃ y, y<n ∧ 0<a y ∧ a y<a i
  · obtain ⟨y,hy,py,low⟩ := older
    have ne : i≠y := by intro e;subst i;omega
    refine ⟨y,hy,py,ne,?_,fun _ => retainRoom ra (fun _ _ u => stays pw py (by omega) u)⟩
    simp only [step,ne,fade,true_and,↓reduceIte]
    split <;> first | omega | split <;> omega
  · obtain ⟨y,hy,free⟩ := unused ok ra
    have ne : i≠y := by intro e;subst i;omega
    refine ⟨y,hy,by omega,ne,?_,?_⟩
    · simp only [step,ne,fade,free,true_and,↓reduceIte]
      split <;> first | omega | split <;> omega
    · intro more
      apply retainRoom ra
      intro k hk pk
      have v : a i≤a k := Nat.le_of_not_gt (fun e => older ⟨k,hk,pk,e⟩)
      exact Nat.lt_of_lt_of_le (by omega : 0<a k-1) (by
        by_cases eq : k=y
        · subst k;simp [step];omega
        · have t := slow (a:=a) (w:=w) eq;omega)

theorem due (pw : 0<w) (ok : proper n w a) (ra : room n w a)
    (fb : fit n w b) (same : agree n w true d a b) (hi : i<n) :
    min d (b i) ≤ a i := by
  induction d generalizing a b with
  | zero => simp
  | succ d ih =>
    have now := (same _ hi).1
    have limit := fb _ hi
    by_cases live : 0<a i ∧ a i≤w
    · obtain ⟨x,hx,go,ne,h,retain⟩ := advance pw ok ra hi live.1 live.2
      have next := (same x hx).2 go
      have lower := slow (a:=b) (w:=w) ne
      by_cases more : 1<a i
      · have := ih (step_proper ok hx go) (retain more) (step_fit fb x) next
        omega
      · cases d with
        | zero => omega
        | succ d =>
          have after := (next i hi).1
          omega
    · omega
end Clock
