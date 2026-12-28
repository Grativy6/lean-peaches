import Play
namespace Sections
open DeskRoutes

abbrev Net := Nat → Nat → Nat
abbrev Meter := Nat → Nat → Nat → Nat
abbrev Levels := Nat → Nat
-- A zero tariff means unavailable. Index an undirected measurement
-- by its smaller cut first. Cut positions run from 0 to n inclusive.
def fee (p : Net) (i j : Nat) := p (min i j) (max i j)
def legal (n : Nat) (p : Net) (i j : Nat) :=
  i≤n ∧ j≤n ∧ i≠j ∧ 0<fee p i j
inductive Walk (n : Nat) (p : Net) : Nat → Nat → Prop
  | start : Walk n p 0 0
  | step {i j b} (old : Walk n p i b) (edge : legal n p i j) : Walk n p j (b+fee p i j)
def reaches (n : Nat) (p : Net) (b : Nat) := ∃ k, Walk n p n k ∧ k≤b

def num (b : Bool) := if b then 1 else 0
def before (w : Setting) : Nat → Nat
  | 0 => 0
  | i+1 => before w i + num (w i)
def tally (i j : Nat) (w : Setting) := before w (max i j)-before w (min i j)
def reading (m : Meter) (i j : Nat) (w : Setting) :=
  m (min i j) (max i j) (tally i j w)
def menu (n : Nat) (p : Net) (m : Meter) : Rule := fun q c =>
  ∃ i j, legal n p i j ∧ c=fee p i j ∧ ∀ w,q w=reading m i j w
def faithful (m : Meter) := ∀ i j u v, i<j → u≤j-i → v≤j-i →
  m i j u=m i j v → u%2=v%2
def count : Meter := fun _ _ u => u
def crossing : Meter := fun _ _ u => u%2

theorem countGood : faithful count := by intro i j u v _ _ _ h;change u=v at h;rw [h]
theorem changeGood : faithful crossing := by intro _ _ _ _ _ _ _ h;exact h
theorem symmFee (p : Net) (i j : Nat) : fee p i j=fee p j i := by
  unfold fee;rw [Nat.min_comm,Nat.max_comm]
theorem flip {n i j : Nat} {p : Net} (h : legal n p i j) : legal n p j i := by
  rw [legal,symmFee];exact ⟨h.2.1,h.1,Ne.symm h.2.2.1,h.2.2.2⟩
theorem parity (w : Setting) (i : Nat) : before w i%2=num (track w i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [before,track]
    unfold num at *
    cases h:track w i <;> cases e:w i <;> simp [h] at * <;> omega

theorem span (w : Setting) (i j : Nat) (h : i≤j) :
    before w i≤before w j ∧ before w j≤before w i+(j-i) := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero h;subst i;simp
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i;simp
    have small := ih (by omega);simp only [before]
    unfold num;split <;> omega
theorem fits (w : Setting) (i j : Nat) :
    tally i j w≤max i j-min i j := by
  have := span w (min i j) (max i j) (by omega);unfold tally;omega
theorem carry {m : Meter} {i j : Nat} {a b : Setting} (good : faithful m)
    (ne : i≠j) (x : track a i=track b i) (y : reading m i j a=reading m i j b) :
    track a j=track b j := by
  have same := good (min i j) (max i j) _ _ (by omega) (fits a i j) (fits b i j) y
  have h : before a i%2=before b i%2 := by rw [parity,parity,x]
  have v : before a j%2=before b j%2 := by
    unfold tally at same
    by_cases u : i≤j
    · rw [Nat.min_eq_left u,Nat.max_eq_right u] at same
      have := span a _ _ u;have := span b _ _ u;omega
    · have z : j≤i := by omega
      rw [Nat.min_eq_right z,Nat.max_eq_left z] at same
      have := span a _ _ z;have := span b _ _ z;omega
  rw [parity,parity] at v
  cases p:track a j <;> cases q:track b j <;> simp [num,p,q] at v ⊢

-- Read the path as a fixed list. The end of a section may be visited
-- before its start, since a change of track has the same effect backwards.
theorem takePath {n j k : Nat} {p : Net} {m : Meter} (good : faithful m)
    (path : Walk n p j k) :
    ∃ l, licensed (menu n p m) l ∧ bill l=k ∧ distinguishes j l := by
  induction path with
  | start => exact ⟨[],by intro _ h;contradiction,rfl,fun _ _ _ => rfl⟩
  | @step i j b _ h ih =>
    obtain ⟨l,fit,cost,read⟩ := ih
    refine ⟨(reading m i j,fee p i j)::l,?_,by rw [bill,cost,Nat.add_comm],?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with e|inside
      · subst q;exact ⟨i,j,h,rfl,fun _ => rfl⟩
      · exact fit _ inside
    · intro a b same
      obtain ⟨head,tail⟩ := (consAgree _ _).mp same
      exact carry good h.2.2.1 (read a b tail) head
theorem upper {n b : Nat} {p : Net} {m : Meter}
    (good : faithful m) (has : reaches n p b) : fixed n (menu n p m) b := by
  obtain ⟨k,path,cost⟩ := has
  obtain ⟨l,valid,eq,yes⟩ := takePath good path
  exact ⟨l,valid,eq.symm ▸ cost,yes⟩
end Sections
