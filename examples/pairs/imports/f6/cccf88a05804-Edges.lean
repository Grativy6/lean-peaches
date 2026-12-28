import Track
namespace Edges
open Track
set_option maxHeartbeats 1500000

def spaced (x : Plan) (d : Nat) := ∀ i j, i≤j → j≤d → x i+2*j≤x j+2*i
def distinct (x : Plan) (d : Nat) := ∀ i j, i<j → j≤d → x i%17≠x j%17
def track (x : Plan) := x 0=0 ∧ spaced x 16 ∧ distinct x 16 ∧ x 16≤48
def related (x y : Plan) (t : Nat) :=
  x t%17=y (t+1)%17 ∧ x (t+1)%17=y t%17 ∧ ∀ i, i≤16 → i≠t → i≠t+1 → x i=y i

theorem path {s : Plan} (V : valid s) (H : high s) : track (mark s) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i j l _
    have a := marked s i
    have b := marked s j
    have c := dist s i j l
    omega
  · intro i j l h e
    exact V _ _ l h ((link _ _ _ _).mp e)
  · have a := marked s 16
    unfold high price at H
    omega

theorem limits {x : Plan} (X : track x) (i : Nat) (l : i≤16) :
    2*i≤x i ∧ x i≤2*i+16 := by
  obtain ⟨e,h,_,g⟩ := X
  have a := h 0 i (by omega) l
  have b := h i 16 l (by omega)
  omega

theorem relation {s v : Plan} {t : Nat} (H : paired s v t)
    (X : track (mark s)) (Y : track (mark v)) : related (mark s) (mark v) t := by
  refine ⟨(link ..).mpr H.1,(link ..).mpr H.2.1,?_⟩
  intro i I A B
  have u := limits X i I
  have v' := limits Y i I
  have e := (link ..).mpr (H.2.2 i I A B)
  omega

theorem rises {x y : Plan} {t : Nat} (X : track x) (Y : track y)
    (T : neighbor t) (R : related x y t) :
    y (t+1)=x t+17 ∨ x (t+1)=y t+17 := by
  unfold neighbor at T
  have L := limits X t (by omega)
  have U := limits X (t+1) (by omega)
  have l := limits Y t (by omega)
  have u := limits Y (t+1) (by omega)
  have a := X.2.1 t (t+1) (by omega) (by omega)
  have b := Y.2.1 t (t+1) (by omega) (by omega)
  obtain ⟨p,q,_⟩ := R
  omega

def skip (t i : Nat) := if i≤t then i else i+1
def trim (x : Plan) (t i : Nat) := if i≤t then x i else x (i+1)-17

-- Delete the intervening mark and pull the suffix back one period.
theorem strip {x y : Plan} {t : Nat} (T : neighbor t) (X : track x) (Y : track y)
    (R : related x y t) (U : y (t+1)=x t+17) :
    trim x t 0=0 ∧ trim x t 15≤31 ∧ spaced (trim x t) 15 ∧
      ∀ i, i≤15 → trim x t i%17=x (skip t i)%17 := by
  unfold neighbor at T
  obtain ⟨lo,F,_,hi⟩ := X
  obtain ⟨_,G,_,h⟩ := Y
  have wide (j : Nat) (l : t<j) (a : j≤15) : x t+2*j+17≤x (j+1)+2*t := by
    have e := G (t+1) (j+1) (by omega) (by omega)
    rw [← R.2.2 (j+1) (by omega) (by omega) (by omega)] at e
    omega
  refine ⟨lo,?_,?_,?_⟩
  · unfold trim
    split
    · have e : t=15 := by omega
      subst t
      change y 16=x 15+17 at U
      omega
    · change x 16-17≤31
      omega
  · intro i j I J
    unfold trim
    split <;> split
    · exact F _ _ I (by omega)
    · have a := wide j (by omega) J
      have b := F i t (by omega) (by omega)
      omega
    · omega
    · have a := wide i (by omega) (by omega)
      have b := F (i+1) (j+1) (by omega) (by omega)
      omega
  · intro i I
    unfold trim skip
    split
    · rfl
    · have a := wide i (by omega) I
      omega

theorem flat {g : Plan} (A : g 0=0) (B : g 15≤31)
    (F : spaced g 15) (D : distinct g 15) : ∀ i, i≤15 → g i=2*i := by
  have bound (i : Nat) (I : i≤15) : 2*i≤g i ∧ g i≤2*i+1 := by
    have a := F 0 i (by omega) I
    have b := F i 15 I (by decide)
    omega
  have a := bound 8 (by decide)
  have b := D 0 8 (by decide) (by decide)
  have c := F 7 8 (by decide) (by decide)
  have d := bound 7 (by decide)
  have e := D 7 15 (by decide) (by decide)
  have h := bound 15 (by decide)
  have last : g 15=30 := by omega
  intro i I
  have lo := bound i I
  have up := F i 15 I (by decide)
  omega

theorem absent (a : Nat) (h : a≤48) (D : ∀ i, i≤15 → a%17≠(2*i)%17) :
    a=15 ∨ a=32 := by
  let r := a%17
  have l : r<17 := Nat.mod_lt _ (by decide)
  by_cases even : r%2=0
  · exact False.elim (D (r/2) (by omega) (by unfold r;omega))
  by_cases edge : r=15
  · unfold r at edge; omega
  · exact False.elim (D (r/2+9) (by omega) (by unfold r;omega))

def middle (t : Nat) := t=7 ∨ t=8
def liftPoint (t i : Nat) :=
  if i≤t then 2*i else if i=t+1 then (if t≤6 then 15 else 32) else 2*i+15
def prototype (t i : Nat) := (17-liftPoint t i%17)%17

theorem oriented {t : Nat} {x y : Plan} (T : neighbor t) (X : track x) (Y : track y)
    (R : related x y t) (U : y (t+1)=x t+17) :
    ¬middle t ∧ ∀ i, i≤16 → x i=liftPoint t i := by
  obtain ⟨a,b,f,g⟩ := strip T X Y R U
  have D := X.2.2.1
  have C : distinct (trim x t) 15 := by
    intro i j l h
    rw [g i (by omega),g j h]
    apply D <;> unfold skip <;> split <;> (try split) <;> omega
  have A := flat a b f C
  unfold neighbor at T
  have lo (i : Nat) (I : i≤t) : x i=2*i := by
    have e := A i (by omega)
    rwa [trim,ite_eq_left I] at e
  have hi (i : Nat) (l : t+1<i) (h : i≤16) : x i=2*i+15 := by
    have e := A (i-1) (by omega)
    rw [trim,ite_eq_right (show ¬i-1≤t by omega),Nat.sub_add_cancel (by omega)] at e
    omega
  have off (i : Nat) (I : i≤15) : x (t+1)%17≠(2*i)%17 := by
    rw [← A _ I,g _ I,skip]
    split
    · exact Ne.symm (D _ _ (by omega) (by omega))
    · exact D _ _ (by omega) (by omega)
  have L := limits X (t+1) (by omega)
  have Z := absent _ (by omega : x (t+1)≤48) off
  have M : ¬ middle t := by
    rintro (rfl|rfl)
    · have A9 := hi 9 (by decide) (by decide)
      have B8 := X.2.1 8 9 (by decide) (by decide)
      change x 8=15 ∨ x 8=32 at Z
      change 2*8≤x 8 ∧ x 8≤2*8+16 at L
      omega
    · have A8 := limits Y 8 (by decide)
      have B9 := Y.2.1 8 9 (by decide) (by decide)
      have E : x 9%17=y 8%17 := R.2.1
      have H := lo 8 (by decide)
      change x 9=15 ∨ x 9=32 at Z
      change y 9=x 8+17 at U
      change 2*9≤x 9 ∧ x 9≤2*9+16 at L
      omega
  refine ⟨M,?_⟩
  intro i I
  unfold liftPoint
  split
  · exact lo _ (by omega)
  · split
    · subst i
      unfold middle at M
      split <;> omega
    · exact hi _ (by omega) I

theorem exact_tags {s v : Plan} {t : Nat} (T : neighbor t) (H : paired s v t)
    (X : track (mark s)) (Y : track (mark v)) (U : mark v (t+1)=mark s t+17) :
    ¬middle t ∧ same s (prototype t) := by
  obtain ⟨N,G⟩ := oriented T X Y (relation H X Y) U
  refine ⟨N,?_⟩
  intro i I
  by_cases i0 : i=0
  · subst i; rfl
  · rw [←recover,G _ I,tag,ite_eq_right i0,prototype,Nat.mod_mod]

theorem forced {s v : Plan} {t : Nat} (T : neighbor t) (H : paired s v t)
    (X : track (mark s)) (Y : track (mark v)) :
    ¬middle t ∧ (same s (prototype t) ∨ same v (prototype t)) := by
  rcases rises X Y T (relation H X Y) with e|e
  · have p := exact_tags T H X Y e
    exact ⟨p.1,Or.inl p.2⟩
  · have p := exact_tags T (reversed H) Y X e
    exact ⟨p.1,Or.inr p.2⟩

end Edges
