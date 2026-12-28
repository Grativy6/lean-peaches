import Roster16
namespace Window.Cuts

def lowerBound (p : Tariff) (v : ℕ) := ∀ xs,small xs → v≤bill p xs
def winner (p : Tariff) (v : ℕ) (xs : Sheet) :=
  small xs ∧ bill p xs=v ∧ lowerBound p v
def lone (p : Tariff) (xs : Sheet) := winner p (bill p xs) xs ∧
  ∀ ys,winner p (bill p xs) ys → ys.Perm xs
def distinct (p : Tariff) := (∀ x, x≤65 → 0<p x) ∧
  ∀ x y, x≤65 → y≤65 → p x=p y → x=y
def a := Mixed.times a4 4
def b := Mixed.times b4 4
def c := Mixed.times c4 4
def repeated (x : ℕ) := block x ++ block x
def pool := [a,b,c,r16,s16] ++ posts.map repeated
def pureFloor (p : Tariff) (v : ℕ) := ∀ xs∈pool,v≤bill p xs

theorem pure_small (xs : Sheet) (m : xs∈pool) : small xs := by
  apply (catalogue _).mp
  simp only [pool,List.mem_append,List.mem_cons,List.not_mem_nil,List.mem_map,or_false] at m
  rcases m with (rfl|rfl|rfl|rfl|rfl)|⟨x,e,rfl⟩
  · exact Or.inl ⟨4,0,0,[],⟨by simp,rfl⟩,.refl _⟩
  · exact Or.inl ⟨0,4,0,[],⟨by simp,rfl⟩,.refl _⟩
  · exact Or.inl ⟨0,0,4,[],⟨by simp,rfl⟩,.refl _⟩
  · exact Or.inr (Or.inl (.refl _))
  · exact Or.inr (Or.inr (.refl _))
  · exact Or.inl ⟨0,0,0,[x,x],⟨by simp [e],rfl⟩,
      by simp [pieces,Ladder.pieces,Ladder.blocks,Mixed.clean,Mixed.times,block,repeated]⟩

structure Quote (p : Tariff) (v : ℕ) : Prop where
  pa : v ≤ 4*bill p a4
  pb : v ≤ 4*bill p b4
  pc : v ≤ 4*bill p c4
  pe : ∀ x∈posts,v ≤ 2*bill p (block x)
  pr : v ≤ bill p r16
  ps : v ≤ bill p s16

variable {p : Tariff} {v i j k : ℕ} {zs : Sheet}

theorem quote (q : pureFloor p v) : Quote p v := by
  refine ⟨?_,?_,?_,?_,q _ (by simp [pool] : r16∈pool),q _ (by simp [pool] : s16∈pool)⟩
  · rw [←scale]
    exact q a (by simp [pool])
  · rw [←scale]
    exact q b (by simp [pool])
  · rw [←scale]
    exact q c (by simp [pool])
  · intro x m
    rw [two_mul,←add]
    exact q _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x,m,rfl⟩)))

theorem charge (q : Quote p v) (g : ∀ x∈zs,x∈posts) :
    zs.length*v ≤ 2*bill (fun x => bill p (block x)) zs := by
  induction zs with
  | nil => simp
  | cons x ys ih =>
    have u := q.pe x (g x List.mem_cons_self)
    have t := ih (fun y m => g y (List.mem_cons_of_mem _ m))
    rw [List.length_cons,Nat.succ_mul]
    change _ ≤ 2*(bill p (block x) + bill (fun y => bill p (block y)) ys)
    omega

theorem step (i : ℕ) {x : ℕ} (h : v≤4*x) : i*v≤4*(i*x) := by
  exact (Nat.mul_le_mul_left i h).trans_eq (Nat.mul_left_comm _ _ _)

theorem required (q : Quote p v) (h : regular i j k zs) :
    v≤bill p (pieces i j k zs) := by
  have t := congrArg (· * v) h.2
  simp only [Nat.add_mul,Nat.mul_assoc] at t
  have w := charge q h.1
  have i' := step i q.pa
  have j' := step j q.pb
  have k' := step k q.pc
  rw [pieces_cost]
  omega

theorem price (p : Tariff) (v : ℕ) : lowerBound p v ↔ pureFloor p v := by
  constructor
  · exact fun h x m => h _ (pure_small x m)
  · intro l xs s
    have q := quote l
    rcases (catalogue xs).mpr s with ⟨_,_,_,_,h,e⟩|e|e <;> rw [rearrange p e]
    · exact required q h
    · exact q.pr
    · exact q.ps

end Window.Cuts
