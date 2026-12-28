import Covers
namespace Gaps
open Bell Covers

abbrev MapN := Nat → Nat
abbrev Mask := Nat → Bool
def inPlay (n : Nat) (p : Mask) (x : Nat) := x<n ∧ p x=true

/-- a lists the first location in each linear parity run.
f tags every allowed location. b fixes the parity of the first run. -/
def Runs (n : Nat) (p : Mask) (l b : Nat) (a f : MapN) :=
  (∀ j < l, inPlay n p (a j) ∧ f (a j)=j) ∧
  ∀ x, inPlay n p x → f x<l ∧ x%2=(b+f x)%2 ∧
    ∀ j < l, a j ≤ x ↔ j ≤ f x
def turns (l : Nat) := if l%2=1 then l else l-1
def Size (n : Nat) (p : Mask) (r : Nat) :=
  ∃ l b a f, Runs n p l b a f ∧ r=turns l

variable {n l b r : Nat} {p : Mask} {a f : MapN}

theorem scan (n : Nat) (p : Mask) : ∃ l b a f, Runs n p l b a f := by
  induction n with
  | zero =>
    refine ⟨0,0,id,id,?_⟩
    simp [Runs,inPlay]
  | succ n ih =>
    obtain ⟨l,b,a,f,h,g⟩ := ih
    by_cases live : p n=true
    · by_cases empty : l=0
      · refine ⟨1,n,fun _ => n,fun _ => 0,?_,?_⟩
        · intro j u
          simp [inPlay,live,show j=0 by omega]
        · rintro x ⟨xn,w⟩
          have : x=n := by
            by_cases e : x<n
            · have := (g x ⟨e,w⟩).1;omega
            omega
          subst x
          simp
      by_cases fresh : n%2=(b+l)%2
      · let A := fun j => if j=l then n else a j
        let F := fun x => if x=n then l else f x
        refine ⟨l+1,b,A,F,?_,?_⟩
        · intro j u
          by_cases e : j=l
          · subst j; simp [A,F,inPlay,live]
          have ⟨⟨z,w⟩,v⟩ := h j (by omega)
          simp [A,e,F,show a j≠n by omega,inPlay,w,v,show a j<n+1 by omega]
        · rintro x ⟨xn,w⟩
          by_cases e : x=n
          · subst x
            simp only [F,ite_true]
            refine ⟨by omega,fresh,?_⟩
            intro j jn
            unfold A
            split
            · omega
            · have := (h j (by omega)).1.1;omega
          have ⟨v,t,z⟩ := g x ⟨by omega,w⟩
          simp only [F,ite_eq_right e]
          refine ⟨by omega,t,?_⟩
          intro j jn
          unfold A
          split
          · omega
          · exact z _ (by omega)
      · let F := fun x => if x=n then l-1 else f x
        refine ⟨l,b,a,F,?_,?_⟩
        · intro j u
          have ⟨⟨z,w⟩,v⟩ := h j u
          exact ⟨⟨by omega,w⟩,by simp [F,show a j≠n by omega,v]⟩
        · rintro x ⟨xn,w⟩
          by_cases e : x=n
          · subst x; simp only [F,ite_true]
            refine ⟨by omega,by omega,?_⟩
            intro j u
            have := (h j u).1.1
            omega
          simp only [F,ite_eq_right e]
          exact g x ⟨by omega,w⟩
    · refine ⟨l,b,a,f,?_,?_⟩
      · intro j u
        have ⟨⟨z,w⟩,v⟩ := h j u
        exact ⟨⟨by omega,w⟩,v⟩
      · rintro x ⟨xn,w⟩
        exact g x ⟨by have : x≠n := fun e => live (e ▸ w);omega,w⟩

theorem exists_size (n : Nat) (p : Mask) : ∃ r, Size n p r := by
  obtain ⟨l,b,a,f,h⟩ := scan n p
  exact ⟨turns l,l,b,a,f,h,rfl⟩

theorem sorted (h : Runs n p l b a f) {i j : Nat} (hi : i<l) (hj : j<l) :
    a i ≤ a j ↔ i ≤ j := by
  have ⟨m,e⟩ := h.1 j hj
  rw [(h.2 _ m).2.2 i hi,e]

theorem color (h : Runs n p l b a f) {i : Nat} (u : i<l) :
    a i%2=(b+i)%2 := by
  have ⟨m,e⟩ := h.1 i u
  rw [(h.2 _ m).2.1,e]

theorem odd (z : 0<l) : (turns l)%2=1 ∧ turns l ≤ l ∧ l ≤ turns l+1 := by
  unfold turns;split <;> omega

theorem privacy (m : Size n p r) (z : 0<n) (s : Nat) :
    Private n s (inPlay n p) ↔ 3 ≤ r := by
  obtain ⟨l,b,a,f,h,rfl⟩ := m
  rw [private_iff z (fun _ v => v.1)]
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,xy,yw,i,j⟩
    have ⟨rx,cx,tx⟩ := h.2 _ hx
    have ⟨ry,cy,ty⟩ := h.2 _ hy
    have ⟨rw',cw,tw⟩ := h.2 _ hw
    have txy := (ty _ rx).mp (Nat.le_trans ((tx _ rx).mpr (Nat.le_refl _)) (Nat.le_of_lt xy))
    have tyw := (tw _ ry).mp (Nat.le_trans ((ty _ ry).mpr (Nat.le_refl _)) (Nat.le_of_lt yw))
    unfold turns
    split <;> omega
  · intro len
    have three : 2<l := by unfold turns at len;split at len <;> omega
    have o := color h (show 0<l by omega)
    have u := color h (show 1<l by omega)
    have v := color h three
    have i := sorted h (show 1<l by omega) (show 0<l by omega)
    have j := sorted h three (show 1<l by omega)
    exact ⟨a 0,a 1,a 2,(h.1 _ (by omega)).1,(h.1 _ (by omega)).1,
      (h.1 _ three).1,by omega,by omega,by omega,by omega⟩
end Gaps
