import FixedLinks
namespace Stamp
open EveryTimestamp

structure Clock (n : Nat) where
  times : Nat → Nat
  sorted : ∀ i j,i≤j → j<n → times i≤times j
variable {n i j k m t : Nat} {p e : Clock n} {f : Link}

theorem count (g : Nat → Nat) (m t : Nat) : below m g t≤m := by
  unfold below;induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [total];unfold bit at *;split <;> omega

theorem more (g : Nat → Nat) (m : Nat) (le : t≤k) :
    below m g t≤below m g k := by
  unfold below;induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [total,total]
    apply Nat.add_le_add ih
    unfold bit;split <;> split <;> omega

theorem early (e : Clock n) (lt : j<n) (t : Nat) :
    j<below n e.times t ↔ e.times j<t := by
  have aux (m : Nat) (l : m≤n) (h : j<m) :
      j<below m e.times t ↔ e.times j<t := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [show below (m+1) e.times t=below m e.times t+bit (e.times m<t) by rfl]
      by_cases same : j=m
      · subst m
        have bound := count e.times j t
        by_cases yes : e.times j<t
        · have all (a : Nat) (ha : a≤j) : below a e.times t=a := by
            induction a with
            | zero => rfl
            | succ a prev =>
              have step := e.sorted a j (by omega) lt
              change below a e.times t+bit (e.times a<t)=a+1
              rw [prev (by omega),show bit (e.times a<t)=1 by simp [bit,show e.times a<t by omega]]
          have := all j (Nat.le_refl _)
          simp [bit,yes,this]
        simp [bit,yes];omega
      have s := e.sorted j m (by omega) l
      have z := ih (by omega) (by omega)
      unfold bit;split <;> omega
  exact aux n (Nat.le_refl _) lt

-- Offset 0 counts explanations strictly before the penalty.
-- Offset 1 includes explanations inside the same clock bucket.
def endpoint (p e : Clock n) (d : Nat) : Order n where
  r i := below n e.times (p.times i+d)
  bound := fun _ _ => count _ _ _
  sorted := fun i j le hi => more _ _ (Nat.add_le_add_right (p.sorted i j le hi) d)
theorem aligned (p e : Clock n) : before (endpoint p e 0) (endpoint p e 1) :=
  fun i _ => more _ _ (show p.times i+0≤p.times i+1 by omega)

def refines (p e : Clock n) (r : Order n) :=
  ∀ i j,i<n → j<n →
    (e.times j<p.times i → j<r.r i) ∧ (p.times i<e.times j → r.r i≤j)

theorem bridge (p e : Clock n) (r : Order n) :
    refines p e r ↔ inside (endpoint p e 0) (endpoint p e 1) r := by
  constructor
  · intro ok
    constructor
    · intro i hi
      change below n e.times (p.times i+0)≤r.r i
      by_cases yes : r.r i<n
      · have := early e yes (p.times i+0)
        have := (ok i _ hi yes).1;omega
      have := count e.times n (p.times i+0);omega
    · intro i hi
      change r.r i≤below n e.times (p.times i+1)
      by_cases yes : below n e.times (p.times i+1)<n
      · have := early e yes (p.times i+1)
        have := (ok i _ hi yes).2;omega
      have := r.bound i hi;omega
  · rintro ⟨l,u⟩ i j hi hj
    have lo := l i hi;have up := u i hi
    simp only [endpoint] at lo up
    have := early e hj (p.times i+0)
    have := early e hj (p.times i+1)
    omega

def attainable (p e : Clock n) (k : Nat) :=
  ∃ r, refines p e r ∧ Possible r k
theorem clockRange (p e : Clock n) (k : Nat) :
    attainable p e k ↔ band (endpoint p e 0) (endpoint p e 1) k := by
  rw [←criterion (aligned p e) k]
  simp only [attainable,allowed,bridge]

def ties (p e : Clock n) (f : Link) :=
  total n fun i => bit (p.times i=e.times (f i))
theorem onClock (p e : Clock n) (_li : i<n) (lj : j<n) :
    (endpoint p e 0).r i≤j ∧ j<(endpoint p e 1).r i ↔ p.times i=e.times j := by
  have l := early e lj (p.times i+0)
  have u := early e lj (p.times i+1)
  simp only [endpoint];omega

theorem difference (p e : Clock n) (ok : Matching n f) :
    score (endpoint p e 0) f=score (endpoint p e 1) f+ties p e f := by
  rw [fullChange (aligned p e) f]
  have aux (m : Nat) (cap : m≤n) :
      total m (change (endpoint p e 0) (endpoint p e 1) f)=
      total m (fun i => bit (p.times i=e.times (f i))) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [total,total,ih (by omega)]
      simp only [change,bit,onClock p e cap (ok.1 m cap)]
  exact congrArg _ (aux n (Nat.le_refl _))

def clear (p e : Clock n) := ∀ i j,i<n → j<n → p.times i≠e.times j
theorem exactly (p e : Clock n) :
    stable (endpoint p e 0) (endpoint p e 1) ↔ clear p e := by
  rw [rigid (aligned p e)]
  constructor
  · intro all i j hi hj tie
    have := (onClock p e hi hj).mpr tie
    have := all i hi;omega
  · intro no i hi
    have le := aligned p e i hi
    by_cases eq : (endpoint p e 0).r i=(endpoint p e 1).r i
    · exact eq
    have lt : (endpoint p e 0).r i<n := by have := (endpoint p e 1).bound i hi;omega
    exact (no i _ hi lt ((onClock p e hi lt).mp ⟨Nat.le_refl _,by omega⟩)).elim

end Stamp
