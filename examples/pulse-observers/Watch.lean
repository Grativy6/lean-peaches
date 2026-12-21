import Staircase

/- For an observer who knows the final number of true events, ask
   whether a specified earlier balance reveals their positions. A
   checkpoint is taken after i events and before knowing the next one. -/
noncomputable section
namespace Watch
open Online OnePlateau

def safeAt (n i : ℕ) (p : Policy) :=
  ∀ a b u v : History, a.length=i → b.length=i →
    (a++u).length=n → (b++v).length=n →
    hits (a++u) = hits (b++v) → p a = p b

def silent (F : Profile) (r : ℕ) := ∀ j, j<r → delta F j = 0

theorem adjacent {n i : ℕ} {p : Policy} {w F : Profile} (v : Valid n w p)
    (f : reports n F p) (lt : i<n) (s : safeAt n i p) : silent F i := by
  intro j l
  let a := prefixOf i j
  let b := prefixOf i (j+1)
  let u := prefixOf (n-i) 1
  let z := prefixOf (n-i) 0
  have la : a.length=i := length_of l.le
  have lb : b.length=i := length_of l
  have lu : u.length=n-i := length_of (by omega)
  have lz : z.length=n-i := length_of (by omega)
  have eq : hits (a++u) = hits (b++z) := by
    change hits (prefixOf i j ++ prefixOf (n-i) 1) =
      hits (prefixOf i (j+1) ++ prefixOf (n-i) 0)
    have add (x y : History) : hits (x++y) = hits x+hits y := List.count_append
    rw [add,add,hits_of,hits_of,hits_of,hits_of,Nat.add_zero]
  have e := s a b u z la lb (by simp [la,lu];omega) (by simp [lb,lz];omega) eq
  rw [determined v f a (by omega),determined v f b (by omega)] at e
  unfold a b at e
  rw [hits_of,hits_of] at e
  exact sub_eq_zero.mpr e.symm

theorem initial {F : Profile} {r : ℕ} (p : silent F r) (j : ℕ) (l : j ≤ r) :
    F j = F 0 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (sub_eq_zero.mp (p j l)).trans (ih (by omega))

theorem checkpoint {n i : ℕ} {p : Policy} {w F : Profile} (v : Valid n w p)
    (f : reports n F p) (lt : i<n) : safeAt n i p ↔ silent F i := by
  refine ⟨adjacent v f lt,?_⟩
  intro e a b _ _ la lb _ _ _
  rw [determined v f a (by omega),determined v f b (by omega)]
  exact (initial e _ ((hits_bound a).trans la.le)).trans
    (initial e _ ((hits_bound b).trans lb.le)).symm

/-- The terminal checkpoint is different. Equal totals follow from
    the original promise without any new restriction. -/
theorem terminal {n : ℕ} {p : Policy} {F : Profile}
    (f : reports n F p) : safeAt n n p := by
  intro a b u v la lb lu lv eq
  have x : u=[] := List.length_eq_zero_iff.mp (by rw [List.length_append] at lu;omega)
  have y : v=[] := List.length_eq_zero_iff.mp (by rw [List.length_append] at lv;omega)
  simp [x,y] at eq
  rw [f a la,f b lb,eq]

/-- Any set of checkpoints with a latest proper time r. -/
theorem latest {n r : ℕ} {p : Policy} {w F : Profile} {seen : ℕ → Prop}
    (v : Valid n w p) (f : reports n F p) (lt : r<n)
    (at_r : seen r) (last : ∀ i, i<n → seen i → i ≤ r) :
    (∀ i, i ≤ n → seen i → safeAt n i p) ↔ silent F r := by
  constructor
  · exact fun q => (checkpoint v f lt).mp (q r lt.le at_r)
  · intro h i l s
    rcases l.eq_or_lt with e|u
    · subst i; exact terminal f
    · exact (checkpoint v f u).mpr (fun j k => h j (lt_of_lt_of_le k (last _ u s)))

def masked (w : Profile) (r i : ℕ) := if i<r then 0 else w i

theorem nonneg {n : ℕ} {w : Profile} (h : ∀ i, i<n → 0 ≤ w i) (r : ℕ) :
    ∀ i, i<n → 0 ≤ masked w r i := by
  intro i l
  unfold masked
  split
  · exact le_rfl
  · exact h i l

theorem reduction {n r : ℕ} {w F : Profile} (lt : r<n) (h : ∀ i, i<n → 0 ≤ w i) :
    (possible n w F ∧ silent F r) ↔ possible n (masked w r) F := by
  rw [Online.criterion,Online.criterion]
  constructor
  · rintro ⟨⟨g,p⟩,s⟩
    refine ⟨g,fun i l j k => ?_⟩
    unfold masked
    split
    · rw [s j (by omega)];exact ⟨le_rfl,le_rfl⟩
    · exact p i l j k
  · rintro ⟨g,p⟩
    refine ⟨⟨g,fun i l j k => ?_⟩,fun j k => ?_⟩
    · have e := p i l j k
      exact ⟨e.1,e.2.trans (by unfold masked; split;exact h i l;exact le_rfl)⟩
    have e := p j (by omega) j le_rfl
    rw [masked,ite_eq_left k] at e
    exact le_antisymm e.2 e.1

def joint (n k r : ℕ) (w F : Profile) :=
  (∃ p, Valid n w p ∧ reports n F p ∧ safeAt n r p) ∧
    ∃ state : History → Fin k, PrivateState.consistent n F state

theorem joint_iff {n k r : ℕ} {w F : Profile} (lt : r<n) (h : ∀ i, i<n → 0 ≤ w i) :
    joint n k r w F ↔ realizable n k (masked w r) F := by
  rw [joint,realizable,← reduction lt h]
  constructor
  · rintro ⟨⟨p,v,s,g⟩,q⟩
    exact ⟨⟨⟨p,v,s⟩,(checkpoint v s lt).mp g⟩,q⟩
  · rintro ⟨⟨⟨p,v,s⟩,g⟩,q⟩
    exact ⟨⟨p,v,s,(checkpoint v s lt).mpr g⟩,q⟩

theorem all_targets {n k r : ℕ} {w : Profile} (kn : k≤n) (lt : r<n)
    (h : ∀ i, i<n → 0 ≤ w i) (demand : Profile) :
    (∃ F, joint n k r w F ∧ ∀ j, j≤n → demand j ≤ F j) ↔
    ∃ p, p<k ∧ ∀ j, j≤n → demand j ≤ profile n k p (masked w r) j := by
  simp only [joint_iff lt h]
  exact Plateaus.criterion kn (nonneg h r) demand

end Watch
