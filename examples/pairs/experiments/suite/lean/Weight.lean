import Offers
import Tally
namespace Trust
open Warning Tally

def degree (n : Nat) (L : Machine) (q : Nat) := sum n (mark L q)
def visit (n : Nat) (L : Machine) (q x y : Nat) :=
  (List.range n).any fun z => decide (z≠x ∧ z≠y ∧ L.next (starts L x y) z=q)
def pay (n : Nat) (L : Machine) (q x y : Nat) :=
  if x=y then 6*one (after L [x]) q
  else if starts L x y=q ∨ starts L y x=q then 3
  else if starts L x y=starts L y x ∧ visit n L q x y=true then 1 else 0

def load (n : Nat) (L : Machine) (q : Nat) :=
  6*one L.start q + square n (pay n L q)
def diag (f : Nat → Nat) (x y : Nat) := f x * one x y
def times (k : Nat) (f : Nat → Nat → Nat) (x y : Nat) := k*f x y
def cap (n : Nat) (L : Machine) (q : Nat) :=
  let f := mark L q
  let k := degree n L q
  if k=1 then times 6 (diag f)
  else if k=2 then times 3 (pair f)
  else if k=3 then pair f else (fun _ _ => 0)

variable {n q x y z : Nat} {L : Machine} {r : Bool}

theorem see : visit n L q x y=true ↔
    ∃ z, z<n ∧ z≠x ∧ z≠y ∧ L.next (starts L x y) z=q := by
  simp only [visit,List.any_eq_true,List.mem_range,decide_eq_true_eq]

theorem origin (ok : correct n r L) : degree n L L.start=0 := by
  have p : ∀ i, i<n → mark L L.start i=0 := by
    intro i hi
    have h := startView ok i hi
    have b := binary L L.start i
    simp at h;omega
  rw [degree,Tally.same p,constant,Nat.zero_mul]

theorem oneView (v : matchList n L q [x]) (hx : x<n) :
    degree n L q=1 ∧ mark L q x=1 := by
  have p : ∀ i, i<n → mark L q i=one x i := by
    intro i hi
    have h := v i hi
    have b := binary L q i
    simp at h;unfold one;split <;> omega
  exact ⟨(Tally.same p).trans (Tally.unit _ hx),(v _ hx).mpr (by simp)⟩

theorem twoView (v : matchList n L q [y,x]) (hx : x<n) (hy : y<n) (ne : x≠y) :
    degree n L q=2 ∧ mark L q x=1 ∧ mark L q y=1 := by
  have p : ∀ i, i<n → mark L q i=one x i + one y i := by
    intro i hi
    have h := v i hi
    have b := binary L q i
    simp at h;unfold one;split <;> split <;> omega
  refine ⟨?_,(v _ hx).mpr (by simp),(v _ hy).mpr (by simp)⟩
  rw [degree,Tally.same p,Tally.add,Tally.unit _ hx,Tally.unit _ hy]

theorem threeView (v : matchList n L q [z,y,x]) (hx : x<n) (hy : y<n) (hz : z<n)
    (ne : x≠y) (zx : z≠x) (zy : z≠y) :
    degree n L q=3 ∧ mark L q x=1 ∧ mark L q y=1 ∧ mark L q z=1 := by
  have p : ∀ i, i<n → mark L q i=one x i + one y i + one z i := by
    intro i hi
    have h := v i hi
    have b := binary L q i
    simp at h;unfold one;split <;> split <;> split <;> omega
  refine ⟨?_,(v _ hx).mpr (by simp),(v _ hy).mpr (by simp),(v _ hz).mpr (by simp)⟩
  rw [degree,Tally.same p,Tally.add,Tally.add,Tally.unit _ hx,Tally.unit _ hy,Tally.unit _ hz]

theorem compatible (ok : correct n r L) (hx : x<n) (hy : y<n) :
    pay n L q x y ≤ cap n L q x y := by
  unfold pay
  split
  · rename_i eq;subst y
    unfold one
    split
    · rename_i here;subst q
      obtain ⟨u,v⟩ := oneView (singleView ok hx) hx
      simp [cap,u,times,diag,one,v]
    · exact Nat.zero_le _
  · rename_i ne
    split
    · rename_i e
      rcases e with e|e <;> subst q
      · obtain ⟨k,a,b⟩ := twoView (pairView ok hx hy) hx hy ne
        simp [cap,k,times,pair,ne,a,b]
      · obtain ⟨k,b,a⟩ := twoView (pairView ok hy hx) hy hx (Ne.symm ne)
        simp [cap,k,times,pair,ne,a,b]
    · split
      · rename_i both
        obtain ⟨z,hz,zx,zy,e⟩ := see.mp both.2
        subst q
        obtain ⟨k,a,b,_⟩ := threeView (triple ok hx hy hz zx zy both.1) hx hy hz ne zx zy
        simp [cap,k,pair,ne,a,b]
      · exact Nat.zero_le _

theorem diagWeight (n : Nat) (f : Nat → Nat) : square n (diag f) = sum n f :=
  Tally.same fun i hi => by unfold diag;rw [Tally.mul,Tally.unit _ hi,Nat.mul_one]
theorem scale (n k : Nat) (f : Nat → Nat → Nat) : square n (times k f)=k*square n f := by
  unfold square times
  have u := Tally.same (n:=n) (f:=fun i => sum n fun j => k*f i j)
    (g:=fun i => k*sum n (f i)) (fun i _ => Tally.mul n k (f i))
  rw [u,Tally.mul]

theorem capSize (n : Nat) (L : Machine) (q : Nat) :
    square n (cap n L q) = if 1≤degree n L q ∧ degree n L q≤3 then 6 else 0 := by
  have p := Tally.pairs (n:=n) (mark L q) (fun i _ => binary _ _ _)
  change square n (pair (mark L q)) + degree n L q=degree n L q * degree n L q at p
  unfold cap
  dsimp only
  by_cases k1 : degree n L q=1
  · simp [k1,scale,diagWeight,show sum n (mark L q)=1 from k1]
  have f : degree n L q=2 ∨ degree n L q=3 ∨
      (degree n L q≠2 ∧ degree n L q≠3) := by omega
  rcases f with k|k|⟨a,b⟩
  · rw [k] at p;simp [k,scale];omega
  · rw [k] at p;simp [k];omega
  · have few : ¬(1≤degree n L q ∧ degree n L q≤3) := by omega
    simp [k1,a,b,few,square,constant]

theorem loadMax (ok : correct n r L) (q : Nat) :
    load n L q≤6 ∧ (4≤degree n L q → load n L q=0) := by
  have u := sMono (n:=n) (a:=pay n L q) (b:=cap n L q)
      (fun _ i _ j => compatible ok i j)
  rw [capSize] at u
  unfold load one
  by_cases start : L.start=q
  · subst q;have := origin ok
    simp [this] at u
    simp [u,this]
  · simp only [start,↓reduceIte]
    split at u <;> omega
end Trust
