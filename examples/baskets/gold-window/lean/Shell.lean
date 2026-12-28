import Fence

namespace Shell
open Dial Fence
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

abbrev Pt := Int × Int
def norm (a b : Int) := a*a+a*b+b*b
def atNorm (n : Int) (p : Pt) := norm p.1 p.2=n
def first (p : Pt) := 0<p.1 ∧ 0≤p.2
def turn (p : Pt) : Pt := (-p.2,p.1+p.2)
def ring6 (p : Pt) :=
  let x := p.1
  let y := p.2
  [p,(-y,x+y),(-x-y,x),(-x,-y),(y,-x-y),(x+y,-x)]
def live (n : Int) := ∃ a b,norm a b=n
def Rep (n a b : Int) := 0<a ∧ 0≤b ∧ norm a b=n
def covers (i j : Int) := ∀ a b,Rep i a b → ∃ c d,Rep j c d ∧ a*d=b*c
def profile (i j : Int) := live i ∧ covers i j ∧ covers j i

theorem identity (a b : Int) : 4*norm a b=3*a*a+(a+2*b)*(a+2*b) := by
  unfold norm;grind
theorem rotation (v : Pt) : norm (turn v).1 (turn v).2=norm v.1 v.2 := by
  unfold turn norm;grind
theorem back (p : Pt) : turn (turn (turn (turn (turn (turn p)))))=p := by
  obtain ⟨x,y⟩ := p;apply Prod.ext <;> simp [turn] <;> omega
theorem sixth (p : Pt) : (ring6 p).length=6 := rfl
theorem stays {p q : Pt} (h : atNorm n p) (v : q∈ring6 p) : atNorm n q := by
  rcases p with ⟨x,y⟩;unfold atNorm norm at h ⊢
  simp only [ring6,List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with v|v|v|v|v|v <;> subst q <;> grind
theorem distinct {p : Pt} (u : 0<n) (h : atNorm n p) : (ring6 p).Nodup := by
  rcases p with ⟨x,y⟩
  have a : x≠0 ∨ y≠0 := by
    by_cases t : x=0
    · right;intro d;subst x;subst y;change 0=n at h;omega
    exact .inl t
  simp only [ring6,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    Prod.mk.injEq,or_false,not_false_eq_true,and_true]
  repeat' first | apply And.intro | (intro r;omega)
theorem wedge (u : 0<n) (h : live n) : ∃ a b,Rep n a b := by
  obtain ⟨x,y,e⟩ := h
  have a : x≠0 ∨ y≠0 := by
    by_cases t : x=0
    · right;intro d;subst x;subst y;change 0=n at e;omega
    exact .inl t
  have f : ∃ q∈ring6 (x,y),first q := by
    by_cases p : 0<x ∧ 0≤y
    · exact ⟨(x,y),by simp [ring6],p⟩
    by_cases q : 0< -y ∧ 0≤x+y
    · exact ⟨(-y,x+y),by simp [ring6],q⟩
    by_cases r : 0< -x-y ∧ 0≤x
    · exact ⟨(-x-y,x),by simp [ring6],r⟩
    by_cases s : 0< -x ∧ 0≤ -y
    · exact ⟨(-x,-y),by simp [ring6],s⟩
    by_cases t : 0<y ∧ 0≤ -x-y
    · exact ⟨(y,-x-y),by simp [ring6],t⟩
    exact ⟨(x+y,-x),by simp [ring6],by simp only [first];omega⟩
  obtain ⟨⟨i,j⟩,b,v⟩ := f
  exact ⟨i,j,v.1,v.2,stays (p:=(x,y)) (n:=n) e b⟩
theorem axis_only {p q : Pt} (a : first p) (b : first q) (v : q∈ring6 p) : p=q := by
  obtain ⟨x,y⟩ := p;obtain ⟨z,w⟩ := q
  simp only [first] at a b
  simp only [ring6,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at v
  exact Prod.ext (by simp;omega) (by simp;omega)
end Shell
