import Ties16
namespace Window.Cuts

def covered (s : List Sheet) (xs : Sheet) := ∃ ys∈s,xs.Perm ys
def atMost (P : Sheet → Prop) (n : ℕ) :=
  ∃ s : List Sheet, s.length≤n ∧ ∀ xs,P xs → covered s xs
def blends := (List.range 5).map (fun j => pieces 0 j (4-j) [])
def six (q : Sheet) (x y : ℕ) := [Mixed.times q 4,Mixed.times q 2++block x,
  Mixed.times q 2++block y,repeated x,block x++block y,repeated y]

variable {p : Tariff} {v i j k : ℕ} {zs q : Sheet}

theorem collapse {i : ℕ} {a q : Sheet} (f : Tariff)
    (u : i=0 ∨ 4*bill p a=v) (e : 4*bill p a=v → a=q) :
    i*bill f a=i*bill f q := by
  rcases u with rfl|u
  · simp
  · rw [e u]

theorem normal_piece (h : regular i j k zs) (e : paid p v i j k zs)
    (a : 4*bill p a4=v → a4=q) (b : 4*bill p b4=v → b4=q)
    (c : 4*bill p c4=v → c4=q) :
    (pieces i j k zs).Perm (Mixed.times q (4-2*zs.length) ++ Ladder.blocks 16 zs) := by
  apply same_bills
  intro f
  have eq : bill f (Ladder.blocks 16 zs)=bill (fun x => bill f (block x)) zs := by
    clear e h
    induction zs with
    | nil => rfl
    | cons z us ih =>
      unfold Ladder.blocks at ih ⊢
      rw [List.flatMap_cons,add,ih]
      rfl
  rw [pieces_cost,add,scale,collapse f e.1 a,collapse f e.2.1 b,
    collapse f e.2.2.1 c,eq,show 4-2*zs.length=i+j+k by have := h.2;omega]
  ring

theorem cover_six (q : Sheet) {x y : ℕ} (s : zs.length≤2) (e : ∀ z∈zs,z=x ∨ z=y) :
    covered (six q x y) (Mixed.times q (4-2*zs.length) ++ Ladder.blocks 16 zs) := by
  have any (r : Sheet) (m : r ∈ six q x y) : covered (six q x y) r := ⟨r,m,.refl _⟩
  match zs with
  | [] => exact any _ (by simp [six,Ladder.blocks])
  | [z] =>
    rcases e z (by simp) with rfl|rfl <;> apply any <;> simp [six,Ladder.blocks,block]
  | [z,w] =>
    have a := e z (by simp)
    have b := e w (by simp)
    simp only [List.length_cons,List.length_nil,Ladder.blocks,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    change covered _ (block z ++ block w)
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · apply any; simp [six,repeated]
    · apply any; simp [six]
    · exact ⟨_,by simp [six],List.perm_append_comm⟩
    · apply any; simp [six,repeated]
  | _::_::_::_ => simp at s

theorem covers_regular (h : distinct p) (v : ℕ) :
    ∃ rs : List Sheet,rs.length≤6 ∧ ∀ i j k zs,regular i j k zs → paid p v i j k zs →
      covered rs (pieces i j k zs) := by
  by_cases t : tied p v
  · refine ⟨blends,by simp [blends],?_⟩
    rintro i j k zs ⟨g,n⟩ ⟨a,_,_,ee⟩
    have iz : i=0 := by have := (unequal h).1;unfold tied at t;omega
    have nil : zs=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun z m => clash h t (g z m) (ee z m)
    subst i zs
    simp only [List.length_nil] at n
    have adj : k=4-j := by omega
    subst k
    exact ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩,.refl _⟩
  · obtain ⟨q,a,b,c⟩ := single_four h t
    obtain ⟨x,y,choose⟩ := two_choices h v
    refine ⟨six q x y,by simp [six],?_⟩
    intro i j k zs g e
    obtain ⟨us,m,r⟩ := cover_six q (zs:=zs) (by have := g.2;omega)
      (fun z u => choose z (g.1 z u) (e.2.2.2 z u))
    exact ⟨_,m,(normal_piece g e a b c).trans r⟩

theorem upper (p : Tariff) (v : ℕ) (h : distinct p) : atMost (winner p v) 8 := by
  obtain ⟨s,len,f⟩ := covers_regular h v
  refine ⟨r16::s16::s,by simp;omega,?_⟩
  rintro xs ⟨small_,e,bound⟩
  rcases (catalogue xs).mpr small_ with ⟨i,j,k,zs,g,t⟩|t|t
  · rw [rearrange p t] at e
    have q := quote ((price _ _).mp bound)
    obtain ⟨ys,m,l⟩ := f i j k zs g (paid_if q g e)
    exact ⟨ys,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m),t.trans l⟩
  · exact ⟨_,by simp,t⟩
  · exact ⟨_,by simp,t⟩
end Window.Cuts
