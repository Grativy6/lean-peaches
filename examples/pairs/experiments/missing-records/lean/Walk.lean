import Quota
namespace Suite
open Trust Warning Clock
abbrev Path := Nat → Nat
-- m is an edge count, so f has m+1 meaningful positions.
def simple (n m : Nat) (f : Path) :=
  (∀ i, i≤m → f i<n) ∧ ∀ i j, i<j → j≤m → f i≠f j

def braid (f : Path) (j : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => f (j+1)::f (j+1)::f j::f j::f (j+1)::braid f (j+1) m
def walk (m : Nat) (f : Path) : Episode := (f 0,braid f 0 m)

variable {f : Path} {n m j a b x y : Nat} {h : List Nat}

theorem twiceLive (x y : Nat) (t : List Nat) : live true (x::x::y::t) y := by
  have top : Clock.run true 2 (x::y::t) x=2 := by simp [Clock.run,Clock.step]
  exact Clock.stays (a:=Clock.run true 2 (x::y::t)) (x:=x) (by decide) (by omega)
    (by omega) (Trust.penultimate _ _ _ _)

theorem five (hx : x<n) (hy : y<n) (fresh : x∉y::h) {l : List Nat}
    (tail : continues n (x::y::y::x::x::y::h) l) :
    continues n (y::h) (x::x::y::y::x::l) :=
  ⟨hx,allowedNew _ fresh,hx,newest _ _ _,hy,twiceLive _ _ _,hy,newest _ _ _,hx,twiceLive _ _ _,tail⟩

theorem safeWalk (count j : Nat) (simplePath : simple n (j+count) f)
    (t : List Nat) (free : ∀ i, j<i → i≤j+count → f i∉t) :
    continues n (f j::t) (braid f j count) := by
  induction count generalizing j t with
  | zero => trivial
  | succ m ih =>
    have hy := simplePath.1 j (by omega)
    have hx := simplePath.1 (j+1) (by omega)
    have ne := simplePath.2 j (j+1) (by omega) (by omega)
    have notSeen := free _ (show j<j+1 by omega) (by omega)
    rw [braid]
    apply five hx hy (by simp [Ne.symm ne,notSeen])
    apply ih (j+1) (by rw [show j+1+m=j+(m+1) by omega];exact simplePath)
    intro i lo hi
    have u := free i (by omega) (by omega)
    have v := simplePath.2 j i (by omega) (by omega)
    have w := simplePath.2 (j+1) i lo (by omega)
    simp [u,Ne.symm v,Ne.symm w]

theorem legalWalk (ok : simple n m f) : legal n (walk m f) := by
  exact ⟨ok.1 _ (Nat.zero_le _),safeWalk m 0 (by simpa) [] (by simp)⟩

theorem sizeBraid (f : Path) (j m : Nat) : (braid f j m).length=5*m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [braid];simp only [List.length_cons,ih];omega
theorem sizeWalk (m : Nat) (f : Path) : length (walk m f)=5*m+1 := by
  simp [length,walk,sizeBraid]

theorem probePair (x y z : Nat) (ne : y≠z) (l : List Nat) :
    taps x y false (z::z::y::y::z::l)=(y,z)::(z,y)::taps y z false l := by
  simp [taps,ne,Ne.symm ne]

def seen (i j : Nat) (es : List Edge) := (i,j)∈es ∧ (j,i)∈es

theorem atBraid (c k start x : Nat) (ok : simple n (start+c) f)
    (lo : start≤k) (hi : k<start+c) :
    seen (f k) (f (k+1)) (taps x (f start) false (braid f start c)) := by
  induction c generalizing start x with
  | zero => omega
  | succ c ih =>
    rw [braid,probePair _ _ _ (ok.2 start (start+1) (by omega) (by omega))]
    by_cases eq : start=k
    · subst k;simp [seen]
    · have a := ih (start+1) (f start)
        (by rw [show start+1+c=start+(c+1) by omega];exact ok) (by omega) (by omega)
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a.1),
             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a.2)⟩

theorem edgeOf (ok : simple n m f) (low : j<m) :
    seen (f j) (f (j+1)) (tested (walk m f)) :=
  atBraid m j 0 (f 0) (by simpa) (by omega) (by omega)

theorem liftEdge {s : Episode} {S : Plan} (mem : s∈S) (entry : seen x y (tested s)) :
    seen x y (allTests S) :=
  ⟨List.mem_flatMap.mpr ⟨s,mem,entry.1⟩,List.mem_flatMap.mpr ⟨s,mem,entry.2⟩⟩

theorem flip {es : List Edge} (h : seen x y es) : seen y x es := ⟨h.2,h.1⟩

theorem times (k : Nat) (F : Nat → Path) (m : Nat) :
    total ((List.range k).map (fun i => walk m (F i)))=k*(5*m+1) := by
  have every : ∀ l : List Nat, total (l.map (fun i => walk m (F i)))=l.length*(5*m+1) := by
    intro l
    induction l with
    | nil => simp [total]
    | cons i t ih => rw [List.map_cons,total,sizeWalk,ih,List.length_cons,Nat.succ_mul t.length,Nat.add_comm]
  rw [every,List.length_range]
end Suite
