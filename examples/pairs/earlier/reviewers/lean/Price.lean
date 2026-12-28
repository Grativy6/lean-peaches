import Shapes
namespace Repair
abbrev Pair := Nat × Bool
def has (L : List Pair) : Stock := fun i x => decide ((i,x) ∈ L)
def within (n : Nat) (t s : Stock) :=
  ∀ i<n, ∀ x, t i x=true → s i x=true
def atMost (n k : Nat) (s : Stock) :=
  ∃ L : List Pair, L.length≤k ∧ within n s (has L)
def normalized (n : Nat) (s : Stock) (k : Nat) :=
  ∃ t, within n t s ∧ atMost n k t ∧ full n true t
def repairable (n : Nat) (g : Bits) (s : Stock) (k : Nat) :=
  ∃ t, within n t s ∧ atMost n k t ∧ Supports n g t

variable {n k i j : Nat} {s t : Stock} {g : Bits}
theorem within_labels (h : within n t s) : within n (labels g t) (labels g s) :=
  fun i d x => h i d (xor x (prefixBit g i))

theorem cost_labels (h : atMost n k t) : atMost n k (labels g t) := by
  obtain ⟨L,d,w⟩ := h
  refine ⟨L.map (fun z => (z.1,xor z.2 (prefixBit g z.1))),by simpa using d,?_⟩
  intro i m x e
  have a : (i,xor x (prefixBit g i)) ∈ L := of_decide_eq_true (w i m _ e)
  apply decide_eq_true
  apply List.mem_map.mpr
  refine ⟨_,a,?_⟩
  dsimp only
  cases x <;> cases prefixBit g i <;> rfl

theorem carried (odd : prefixBit g n=true) :
    repairable n g s k ↔ normalized n (labels g s) k := by
  have undo2 (u : Stock) : labels g (labels g u)=u := funext fun i => funext (label_undo g u i)
  constructor
  · rintro ⟨u,x,y,z⟩
    rw [recode,odd] at z
    exact ⟨_,within_labels x,cost_labels y,z⟩
  · rintro ⟨u,x,y,z⟩
    refine ⟨labels g u,?_,cost_labels y,?_⟩
    · have := within_labels (g:=g) x
      rwa [undo2] at this
    · rw [recode,odd,undo2];exact z

theorem trio_bound (x : trio n t) (part : within n t s) (budget : atMost n k t) :
    trio n s ∧ 3≤k := by
  obtain ⟨a,b,c,u,L,R,C,X,Y,Z⟩ := x
  refine ⟨⟨a,b,c,u,L,R,C,part _ (by omega) _ X,part _ (by omega) _ Y,part _ C _ Z⟩,?_⟩
  obtain ⟨M,h,w⟩ := budget
  let D := [(a,u),(b,!u),(c,u)]
  have unique : D.Nodup := by
    have : a≠c := by omega
    simp [D,Nat.ne_of_lt L,Nat.ne_of_lt R,this]
  have inc : D ⊆ M := by
    intro p E
    simp only [D,List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl
    · exact of_decide_eq_true (w _ (by omega : a<n) _ X)
    · exact of_decide_eq_true (w _ (by omega : b<n) _ Y)
    · exact of_decide_eq_true (w _ C _ Z)
  exact Nat.le_trans (unique.length_le_of_subset inc) h

theorem box_bound (x : box n t) (part : within n t s) (budget : atMost n k t) :
    box n s ∧ 4≤k := by
  obtain ⟨a,b,L,R,⟨A,B⟩,⟨U,V⟩⟩ := x
  have l : a<n := by omega
  refine ⟨⟨a,b,L,R,⟨part _ l _ A,part _ l _ B⟩,part _ R _ U,part _ R _ V⟩,?_⟩
  obtain ⟨M,h,w⟩ := budget
  let D := [(a,false),(a,true),(b,false),(b,true)]
  have unique : D.Nodup := by simp [D,Nat.ne_of_lt L]
  have inc : D ⊆ M := by
    intro p E
    simp only [D,List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl|rfl
    · exact of_decide_eq_true (w _ l _ A)
    · exact of_decide_eq_true (w _ l _ B)
    · exact of_decide_eq_true (w _ R _ U)
    · exact of_decide_eq_true (w _ R _ V)
  exact Nat.le_trans (unique.length_le_of_subset inc) h

theorem trio_use (x : trio n s) (k3 : 3≤k) : normalized n s k := by
  obtain ⟨a,b,c,u,L,R,C,X,Y,Z⟩ := x
  let D := [(a,u),(b,!u),(c,u)]
  refine ⟨has D,?_,⟨D,k3,fun _ _ _ e => e⟩,(full_iff ..).mpr (trio_ok ?_)⟩
  · intro i _ v e
    simp [has,D] at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  · exact ⟨a,b,c,u,L,R,C,by simp [has,D],by simp [has,D],by simp [has,D]⟩

theorem box_use (x : box n s) (k4 : 4≤k) : normalized n s k := by
  obtain ⟨a,b,L,R,⟨A,B⟩,⟨U,V⟩⟩ := x
  let D := [(a,false),(a,true),(b,false),(b,true)]
  refine ⟨has D,?_,⟨D,k4,fun _ _ _ e => e⟩,(full_iff ..).mpr (box_ok ?_)⟩
  · intro i _ v e
    simp [has,D] at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  · exact ⟨a,b,L,R,by simp [double,has,D],by simp [double,has,D]⟩

theorem price (N : 0<n) (odd : prefixBit g n=true) (s : Stock) (k : Nat) :
    repairable n g s k ↔ (trio n (labels g s) ∧ 3≤k) ∨ (box n (labels g s) ∧ 4≤k) := by
  rw [carried odd]
  constructor
  · rintro ⟨t,p,q,r⟩
    exact ((complete_iff N).mp r).imp (fun h => trio_bound h p q) (fun h => box_bound h p q)
  · rintro (⟨h,k3⟩|⟨h,k4⟩)
    · exact trio_use h k3
    · exact box_use h k4
end Repair
