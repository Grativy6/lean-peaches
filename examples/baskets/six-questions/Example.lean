import Six
import ShowAnother

namespace SixQuestions
open Printer RunNames Overlap ThirdChoice

-- Enumerate every canonical clear origin with that public transcript.
def bucket (t : Plan) (q : Nat) : Block :=
  board.filter (fun z => decide (ink t z = q))
def atIndex (t : Plan) (q i : Nat) := (bucket t q).getD i (0,0)
def Plenty (t : Plan) (m : Nat) :=
  ∀ a b, clear 3 a b = true → m ≤ (bucket t (path t a b)).length

theorem bucket_iff {t : Plan} {q : Nat} {z : Cell} :
    z ∈ bucket t q ↔ OnPath 3 t q z.1 z.2 := by
  have h : board.all (fun p => (axis.contains p.1 && axis.contains p.2) && clean p) = true :=
    by decide +kernel
  have back : axis.all (fun i => axis.all (fun j =>
     !(clean (i,j)) || board.contains (i,j))) = true := by decide +kernel
  constructor
  · intro m
    obtain ⟨mem,e⟩ := List.mem_filter.mp m
    obtain ⟨r,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h z mem)
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp r
    exact ⟨⟨axis_lt.mp (List.contains_iff_mem.mp a),axis_lt.mp (List.contains_iff_mem.mp b)⟩,
          c,(show ink t z = q from of_decide_eq_true e)⟩
  · rintro ⟨⟨a,b⟩,c,e⟩
    have hit := List.all_eq_true.mp (List.all_eq_true.mp back _ (axis_lt.mpr a)) _ (axis_lt.mpr b)
    have eq : clean (z.1,z.2) = true := c
    rw [eq] at hit
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hit,decide_eq_true (show ink t z = q from e)⟩

theorem cardinal (t : Plan) (m : Nat) :
    (∃ f g, Guaranteed 3 t m f g) ↔ Plenty t m := by
  constructor
  · rintro ⟨f,g,h⟩ a b good
    let q := path t a b
    let v : Fin m → Cell := fun i => (f q i,g q i)
    have listed : Listed 3 t m f g q := h a b good
    have inj : Function.Injective v := by
      intro i j eq
      exact Fin.ext (listed.2 _ _ i.isLt j.isLt (congrArg Prod.fst eq) (congrArg Prod.snd eq))
    have nd : ((List.finRange m).map v).Nodup :=
      List.pairwise_map.mpr ((List.nodup_finRange _).imp inj.ne)
    have sub : (List.finRange m).map v ⊆ bucket t q := by
      intro x mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact bucket_iff.mpr (listed.1 _ i.isLt)
    have lim := nd.length_le_of_subset sub
    rw [List.length_map,List.length_finRange] at lim
    exact lim
  · intro h
    refine ⟨fun q i => (atIndex t q i).1,fun q i => (atIndex t q i).2,?_⟩
    intro a b c
    let xs := bucket t (path t a b)
    have bound (i : Nat) (hi : i<m) : i < xs.length := Nat.lt_of_lt_of_le hi (h a b c)
    have eq (i : Nat) (hi : i<m) : atIndex t (path t a b) i = xs[i]'(bound i hi) := by
      change xs.getD i _ = _
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (bound i hi)]
      rfl
    constructor
    · intro i hi
      have mem : atIndex t (path t a b) i ∈ xs := by rw [eq i hi];exact List.getElem_mem _
      exact bucket_iff.mp mem
    · intro i j hi hj ea eb
      have pair : atIndex t (path t a b) i = atIndex t (path t a b) j := Prod.ext ea eb
      rw [eq i hi,eq j hj] at pair
      have nd : xs.Nodup := (by decide +kernel : board.Nodup).sublist List.filter_sublist
      have diff := List.pairwise_iff_getElem.mp nd
      change i = j
      rcases Nat.lt_trichotomy i j with lt|e|gt
      · exact (diff _ _ _ _ lt pair).elim
      · exact e
      · exact (diff _ _ _ _ gt pair.symm).elim

def selection (budget : Nat) (rule : Nat → Prop) :=
  ∃ t, depth t ≤ budget ∧ Correct 3 t ∧
    ∀ a b, clear 3 a b = true →
      let n := (bucket t (path t a b)).length
      0 < n ∧ rule n
def reserve (budget m : Nat) :=
  ∃ t, depth t ≤ budget ∧ Correct 3 t ∧ ∃ f g, Guaranteed 3 t m f g
def announced (budget k : Nat) := selection budget (fun n => ShowAnother.Fixed n k)
def privateChoice (budget k : Nat) := selection budget (fun n => ShowAnother.Unseen n k)

theorem convertRule {rule : Nat → Prop} {m : Nat} (p : 0<m)
    (e : ∀ n, 0<n → (rule n ↔ m ≤ n)) (b : Nat) : selection b rule ↔ reserve b m := by
  constructor
  · rintro ⟨t,d,c,h⟩
    refine ⟨t,d,c,(cardinal t m).mpr ?_⟩
    intro a u ok
    have pair := h a u ok
    exact (e _ pair.1).mp pair.2
  · rintro ⟨t,d,c,r⟩
    refine ⟨t,d,c,?_⟩
    intro a u ok
    have size := (cardinal t m).mp r a u ok
    have pos := Nat.lt_of_lt_of_le p size
    exact ⟨pos,(e _ pos).mpr size⟩

theorem posted (b k : Nat) : announced b (k+1) ↔ reserve b (k+1+(k+1)) :=
  convertRule (m:=k+1+(k+1)) (by omega) (fun n h => ShowAnother.split_law n k h) b

theorem unmarked (b k : Nat) : privateChoice b (k+1) ↔ reserve b (k+2) :=
  convertRule (m:=k+2) (by omega) (fun n h => ShowAnother.hidden_law n k h) b

theorem privateTwo (b : Nat) : privateChoice b 2 ↔ 6 ≤ b := by
  rw [unmarked b 1]
  refine Iff.trans ?_ (six_law b)
  constructor
  · rintro ⟨t,d,c,f,g,h⟩
    exact ⟨t,f,g,d,c,h⟩
  · rintro ⟨t,f,g,d,c,h⟩
    exact ⟨t,d,c,f,g,h⟩

theorem publicTwo (b : Nat) : ¬ announced b 2 := by
  intro h
  obtain ⟨t,_,c,f,g,z⟩ := (posted b 1).mp h
  exact tight_law.2 ⟨t,f,g,c,z⟩

end SixQuestions
