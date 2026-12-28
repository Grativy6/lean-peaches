import Canonical
namespace Trust
open Warning Clock

def choice (L : Machine) : Policy :=
  fun x y => decide (mark L (L.next (loc L x y) y) x=1)

-- All bounded states, and all inputs at each of them. Unused natural
-- numbers beyond the specified state budget are not part of the table.
def rules (n : Nat) (L : Machine) (keep : Policy) :=
  (∀ x, x<n → mark L L.start x=0 ∧ L.next L.start x=loc L x x) ∧
  (∀ x y z, x<n → y<n → z<n →
    (mark L (loc L x y) z=1 ↔ z=x ∨ z=y) ∧
    L.next (loc L x y) z = if z=y ∧ keep x y=true then loc L x y else loc L y z)

def named (n : Nat) (L : Machine) :=
  full n L ∧ (∀ x y, x<n → y<n → loc L x y≠L.start) ∧
  ∀ x y u v, x<n → y<n → u<n → v<n → loc L x y=loc L u v → x=u ∧ y=v

variable {n x y z : Nat} {L : Machine} {r : Bool}

theorem initial (ok : correct n r L) (hx : x<n) : mark L L.start x=0 := by
  have h := startView ok x hx
  have b := binary L L.start x
  simp at h;omega

theorem naming (ok : correct n r L) (fit : bounded n (1+n*n) L) (big : 5≤n) :
    named n L := by
  refine ⟨complete ok fit big,?_,fun _ _ _ _ a b c d => uniquePair ok fit big a b c d⟩
  intro i j hi hj e
  have u := (profile ok hi hj hi).mpr (Or.inl rfl)
  rw [e,initial ok hi] at u;contradiction

def prev (x y : Nat) := if x=y then [y] else [y,x]
theorem hist (L : Machine) (x y : Nat) : after L (prev x y)=loc L x y := by
  unfold prev loc
  split <;> rfl

theorem may (r : Bool) (x y z : Nat) :
    lawful r 2 (prev x y) ∧ live r (prev x y) z := by
  unfold prev
  by_cases xy : x=y
  · subst x
    simp only [↓reduceIte]
    refine ⟨head_safe _ _,?_⟩
    by_cases eq : z=y
    · subst z;exact newest _ _ _
    · exact allowedNew _ (by simp [eq])
  · simp only [xy,↓reduceIte]
    refine ⟨pair_safe _ _ _,?_⟩
    by_cases eq : z=y
    · subst z;exact newest _ _ _
    by_cases e : z=x
    · subst z;exact penultimate _ _ _ _
    · exact allowedNew _ (by simp [e,eq])

theorem forcePolicy (ok : correct n r L) : permits n r (choice L) := by
  intro rank i j hi hj ne
  subst r
  have v := valid_cons hj (valid_cons hj (head_valid hi))
  have g : lawful true 2 [j,j,i] := ⟨pair_safe _ _ _,newest _ _ _⟩
  have a := (canTell ok v g hi (again hi hj ne)).mpr (by simp)
  simp only [choice,loc,ne,↓reduceIte,decide_eq_true_eq]
  exact a

theorem forcedStep (ok : correct n r L) (fit : bounded n (1+n*n) L) (big : 5≤n)
    (hx : x<n) (hy : y<n) (hz : z<n) :
    L.next (loc L x y) z =
      if z=y ∧ choice L x y=true then loc L x y else loc L y z := by
  let q := L.next (loc L x y) z
  have all := complete ok fit big
  have v : valid n (prev x y) := by
    unfold prev;split
    · exact head_valid hy
    · exact valid_cons hy (head_valid hx)
  have old : (prev x y).head?=some y := by unfold prev; split <;> rfl
  obtain ⟨p,g⟩ := may r x y z
  have legal : lawful r 2 (z::prev x y) := ⟨p,g⟩
  have afterEq : after L (z::prev x y)=q := by rw [after,hist]
  have inside := valid_cons hz v
  have bound : q<1+n*n := afterEq ▸ fits_after fit inside
  have cur : mark L q z=1 := afterEq ▸
    (canTell ok inside legal hz (newest _ _ _)).mpr (by simp)
  have prior := push ok v p hz g old
  rw [hist] at prior
  obtain ⟨u,hu,ux,uy,uz⟩ := fourth hx hy hz (by omega)
  have fresh : u∉prev x y := by unfold prev;split <;> simp [ux,uy]
  by_cases eq : z=y
  · subst z
    by_cases h : mark L q x=1
    · have pick : choice L x y=true := decide_eq_true h
      simp only [pick]
      by_cases ne : x=y
      · subst x
        refine alone ok all bound hy cur ?_
        intro i hi yes
        change mark L q i=1 at yes
        rw [←afterEq] at yes
        have a := present ok inside legal hi yes
        simpa [prev] using a
      · exact latestPair ok all fit bound hx hy ne h cur inside legal afterEq hu ux uy fresh
    · have pick : choice L x y=false := decide_eq_false h
      simp only [pick,true_and,Bool.false_eq_true,↓reduceIte]
      refine alone ok all bound hy cur ?_
      intro i hi yes
      have diff : i≠x := by intro a;subst i;contradiction
      change mark L q i=1 at yes
      rw [←afterEq] at yes
      have a := present ok inside legal hi yes
      unfold prev at a;split at a <;> simpa [diff] using a
  · simp only [eq,false_and,↓reduceIte]
    exact latestPair ok all fit bound hy hz (Ne.symm eq) prior cur inside legal afterEq hu uy uz fresh

theorem classify (ok : correct n r L) (fit : bounded n (1+n*n) L) (big : 5≤n) :
    named n L ∧ permits n r (choice L) ∧ rules n L (choice L) := by
  refine ⟨naming ok fit big,forcePolicy ok,?_,fun _ _ _ hx hy hz =>
    ⟨profile ok hx hy hz,forcedStep ok fit big hx hy hz⟩⟩
  intro i hi
  exact ⟨initial ok hi,by simp [loc,after]⟩

-- Every non-diagonal policy entry is observable in its own canonical row.
theorem visibleChoice (keep : Policy) (hx : x<n) (hy : y<n) (ne : x≠y) :
    choice (listener n keep) x y=keep x y := by
  rw [choice,loc]
  simp only [ne,↓reduceIte,reachedPair hx hy ne,turn hx hy]
  have yes := table hx hy keep x
  have no := table hy hy keep x
  unfold mark
  cases u : keep x y <;> simp [yes,no,ne]
end Trust
