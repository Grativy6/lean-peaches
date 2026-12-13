import Blocks

/-! Recover an individual route choice from an interior position.
We can save any selection of positions, including several in one block. -/
noncomputable section
namespace PrimeRibbon

def position (f : ℕ → Pt) (xs : List ℕ) (t : ℕ) := ((xs.take t).map f).sum

variable {f : ℕ → Pt} {k r i : ℕ}

theorem at_block (neq : f 2 ≠ f 3) (a b : Bool) (hr : r ≤ 4) :
    position f (source36 a) r = position f (source36 b) r ↔ r%2=0 ∨ a=b := by
  have h : f 3 ≠ f 2 := Ne.symm neq
  have c : f 2 + (f 3 + f 3) ≠ f 3 + (f 2 + f 2) := by
    rw [←add_assoc,←add_assoc,add_comm (f 3) (f 2)]
    exact mt add_left_cancel h
  cases a <;> cases b <;> interval_cases r <;>
    simp [position,source36,h,neq,c,c.symm] <;> abel

theorem block_length (a : Bool) : (source36 a).length = 4 := by cases a <;> rfl

theorem skip (a : Bool) (xs : List Bool) (t : ℕ) :
    position f (blocks (a::xs)) (4+t) =
      (f 2 + f 3 + f 3 + f 2) + position f (blocks xs) t := by
  have low : (source36 a).length ≤ 4+t := by rw [block_length];omega
  rw [position,blocks,List.take_append,List.take_of_length_le low,block_length,
    Nat.add_sub_cancel_left,List.map_append,List.sum_append,position]
  congr 1
  cases a <;> simp [source36] <;> abel

theorem at_list (neq : f 2 ≠ f 3) (x y : List Bool) (hx : i < x.length) (hy : i < y.length)
    (hr : r ≤ 4) :
    position f (blocks x) (4*i+r) = position f (blocks y) (4*i+r) ↔ r%2=0 ∨ x[i]=y[i] := by
  induction i generalizing x y with
  | zero =>
    cases x with
    | nil => simp at hx
    | cons a xs =>
      cases y with
      | nil => simp at hy
      | cons b ys =>
        simpa only [blocks,position,mul_zero,zero_add,List.getElem_cons_zero,
          List.take_append_of_le_length (show r≤(source36 a).length by rwa [block_length]),
          List.take_append_of_le_length (show r≤(source36 b).length by rwa [block_length])] using
          at_block neq a b hr
  | succ i ih =>
    cases x with
    | nil => simp at hx
    | cons a xs =>
      cases y with
      | nil => simp at hy
      | cons b ys =>
        rw [show 4*(i+1)+r=4+(4*i+r) by omega,skip,skip,add_right_inj]
        exact ih xs ys (by simpa using hx) (by simpa using hy)

def atStep (f : ℕ → Pt) (x : Choices k) (b : Fin k) (s : Fin 5) :=
  position f (history x) (1+4*b.val+s.val)

theorem selected (neq : f 2 ≠ f 3) (x y : Choices k) (b : Fin k) (s : Fin 5) :
    atStep f x b s = atStep f y b s ↔ s.val%2=0 ∨ x b=y b := by
  have h := at_list (i:=b.val) (r:=s.val) neq (List.ofFn x) (List.ofFn y)
    (by simp) (by simp) (by omega)
  simp only [List.getElem_ofFn,Fin.eta] at h
  simp only [atStep,position,history,show 1+4*b.val+s.val=4*b.val+s.val+1 by omega,
    List.take_succ_cons,List.map_cons,List.sum_cons,add_right_inj]
  exact h

open CleanPeaches.CorpusReceipt

def samples (f : ℕ → Pt) (keep : Fin k → Fin 5 → Prop) (x : Choices k)
    (s : {s : Fin k × Fin 5 // keep s.1 s.2}) := atStep f x s.1.1 s.1.2

/-- With both steps distinct, a receiver recovers the choice at b
exactly when it saw the first or third interior position there. -/
theorem single (neq : f 2 ≠ f 3) (keep : Fin k → Fin 5 → Prop) (b : Fin k) :
    Decodes allViews (fun x => x b) (samples f keep) ↔
      ∃ s, keep b s ∧ s.val%2=1 := by
  constructor
  · intro yes
    by_contra no
    let x : Choices k := fun _ => false
    let y : Choices k := fun j => decide (j=b)
    have same : samples f keep x=samples f keep y := by
      funext z
      rcases z with ⟨⟨j,s⟩,hs⟩
      apply (selected neq x y j s).mpr
      by_cases hit : j=b
      · subst j
        have : s.val%2≠1 := fun one => no ⟨s,hs,one⟩
        exact .inl (by omega)
      exact .inr (by simp [x,y,hit])
    have eq : x b=y b := (decodes_iff ..).mp yes x y (indistinguishable x y) same
    simp [x,y] at eq
  rintro ⟨s,hs,odd⟩
  apply (decodes_iff ..).mpr
  intro x y _ same
  have eq := (selected neq x y b s).mp (congrFun same ⟨(b,s),hs⟩)
  exact eq.resolve_left (by omega)

theorem every (neq : f 2 ≠ f 3) (keep : Fin k → Fin 5 → Prop) :
    Decodes allViews history (samples f keep) ↔
      ∀ b, ∃ s, keep b s ∧ s.val%2=1 := by
  constructor
  · intro decoder b
    apply (single neq keep b).mp
    apply (decodes_iff ..).mpr
    intro x y same obs
    exact congrFun (histories ((decodes_iff ..).mp decoder x y same obs)) b
  intro enough
  apply (decodes_iff ..).mpr
  intro x y same obs
  exact congrArg history (funext fun b => (decodes_iff ..).mp ((single neq keep b).mpr (enough b))
    x y same obs)

#print axioms PrimeRibbon.selected
#print axioms PrimeRibbon.single
#print axioms PrimeRibbon.every
end PrimeRibbon
