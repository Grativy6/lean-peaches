import Walk
namespace Suite
-- Read i, i-1, i+1, i-2, ... on a ring of 2k names.
def zig (k i : Nat) : Path := fun j =>
  if j%2=0 then i+j/2
  else if j/2<i then i-1-j/2 else 2*k+i-1-j/2

-- On an odd alphabet, connect the ends through 2k and remove the first
-- edge. The removed edges form one more path, called seam.
def loop (k i : Nat) : Path := fun j =>
  if j=2*k then i else if j+1=2*k then 2*k else zig k i (j+1)
def seam (k : Nat) : Path := fun j => if j=0 then 2*k-1 else j-1

variable {k i u v : Nat}

theorem zigFit (hi : i<k) : simple (2*k) (2*k-1) (zig k i) := by
  constructor
  · intro j hj
    unfold zig;split <;> first | omega | split <;> omega
  · intro a b lt hb
    unfold zig
    repeat first | omega | split

theorem endpoints (hi : i<k) :
    zig k i 0=i ∧ zig k i 1=seam k i ∧ zig k i (2*k-1)=k+i := by
  unfold zig seam
  constructor
  · simp
  constructor <;> repeat first | omega | split

theorem loopFit (hi : i<k) : simple (2*k+1) (2*k) (loop k i) := by
  obtain ⟨bound,diff⟩ := zigFit hi
  have first := (endpoints hi).1
  constructor
  · intro j hj;unfold loop
    split
    · omega
    split
    · omega
    have := bound (j+1) (by omega)
    omega
  · intro a b lt hb
    unfold loop
    by_cases last : b=2*k
    · simp only [show a≠2*k by omega,last,↓reduceIte]
      split
      · omega
      have e := diff 0 (a+1) (by omega) (by omega)
      rw [first] at e;exact Ne.symm e
    · simp only [show a≠2*k by omega,show a+1≠2*k by omega,last,↓reduceIte]
      split
      · have := bound (a+1) (by omega);omega
      exact diff _ _ (by omega) (by omega)

theorem seamFit (pos : 0<k) : simple (2*k+1) k (seam k) := by
  constructor
  · intro j hj;unfold seam;split <;> omega
  · intro a b lt hb;unfold seam;split <;> split <;> omega

theorem up (k i t : Nat) : zig k i (2*t)=i+t := by
  unfold zig;split <;> omega
theorem down (k i t : Nat) :
    zig k i (2*t+1)=if t<i then i-1-t else 2*k+i-1-t := by
  unfold zig;split
  · omega
  rw [show (2*t+1)/2=t by omega]

def adjacent (m u v : Nat) (f : Path) :=
  ∃ j, j<m ∧ ((f j=u ∧ f (j+1)=v) ∨ (f j=v ∧ f (j+1)=u))
theorem leftHalf (hi : i<k) (lt : u<v) (mid : u+v=2*i ∨ u+v+1=2*i) :
    adjacent (2*k-1) u v (zig k i) := by
  let t:=i-u-1
  have odd : zig k i (2*t+1)=u := by rw [down];split <;> omega
  rcases mid with a|b
  · refine ⟨2*t+1,by omega,Or.inl ⟨odd,?_⟩⟩
    rw [show 2*t+1+1=2*(t+1) by omega,up];omega
  · exact ⟨2*t,by omega,Or.inr ⟨by rw [up];omega,odd⟩⟩

theorem rightHalf (hi : i<k) (lt : u<v) (limit : v<2*k)
    (mid : u+v=2*(k+i) ∨ u+v+1=2*(k+i)) :
    adjacent (2*k-1) u v (zig k i) := by
  let t:=2*k+i-1-v
  have odd : zig k i (2*t+1)=v := by rw [down];split <;> omega
  rcases mid with a|b
  · refine ⟨2*t+1,by omega,Or.inr ⟨odd,?_⟩⟩
    rw [show 2*t+1+1=2*(t+1) by omega,up];omega
  · exact ⟨2*t,by omega,Or.inl ⟨by rw [up];omega,odd⟩⟩

-- The rounded midpoint locates the path, before or after wraparound.
theorem locate (lt : u<v) (hi : v<2*k) :
    ∃ i, i<k ∧ adjacent (2*k-1) u v (zig k i) := by
  let c := (u+v+1)/2
  by_cases low : c<k
  · exact ⟨c,low,leftHalf low lt (by omega)⟩
  · have a : c-k<k := by omega
    exact ⟨c-k,a,rightHalf a lt hi (by omega)⟩

theorem shift (hi : i<k) (j : Nat) (hj : j<2*k-1) :
    adjacent k (zig k i j) (zig k i (j+1)) (seam k) ∨
      adjacent (2*k) (zig k i j) (zig k i (j+1)) (loop k i) := by
  by_cases cut : j=0
  · subst j
    left;refine ⟨i,hi,Or.inr ⟨(endpoints hi).2.1.symm,?_⟩⟩
    rw [(endpoints hi).1]
    simp [seam]
  · right
    refine ⟨j-1,by omega,Or.inl ⟨?_,?_⟩⟩ <;>
      simp only [loop,show j-1+1=j by omega] <;> repeat first | rfl | omega | split

theorem spoke (hi : i<k) :
    adjacent (2*k) i (2*k) (loop k i) ∧ adjacent (2*k) (k+i) (2*k) (loop k i) := by
  constructor
  · exact ⟨2*k-1,by omega,Or.inr ⟨by unfold loop;split <;> first | omega | split <;> omega,
      by rw [show 2*k-1+1=2*k by omega];simp [loop]⟩⟩
  · refine ⟨2*k-2,by omega,Or.inl ⟨?_,?_⟩⟩
    · have end' := (endpoints hi).2.2
      unfold loop
      rw [show 2*k-2+1=2*k-1 by omega]
      split <;> first | omega | split <;> omega
    · unfold loop
      split <;> first | omega | split <;> omega

theorem oddLocate (lt : u<v) (hi : v<2*k+1) :
    adjacent k u v (seam k) ∨ ∃ i, i<k ∧ adjacent (2*k) u v (loop k i) := by
  by_cases end' : v=2*k
  · subst v;right
    by_cases a : u<k
    · exact ⟨u,a,(spoke a).1⟩
    · have b : u-k<k := by omega
      have e := (spoke b).2
      rw [show k+(u-k)=u by omega] at e
      exact ⟨_,b,e⟩
  obtain ⟨i,lt',j,hj,h⟩ := locate lt (show v<2*k by omega)
  have adj := shift lt' j hj
  rcases adj with s|s
  · left
    obtain ⟨r,hr,p⟩ := s
    refine ⟨r,hr,?_⟩;omega
  · right;refine ⟨i,lt',?_⟩
    obtain ⟨r,hr,p⟩ := s
    exact ⟨r,hr,by omega⟩
end Suite
