import Grouping
namespace SixQuestions
open Printer RunNames Overlap Overlap.Plan
set_option maxRecDepth 6000
set_option maxHeartbeats 2600000

def node (s : Bool) (f : Profile → Bool) (k : Bool → Plan) :=
  if s then askA f k else askB f k
def input (s : Bool) (f : Profile → Bool) (z : Cell) := f (digit (coord s z))
def Good (t : Plan) (x : List Nat) :=
  ∀ i ∈ x, ∀ j ∈ x, outcome t (digit i) (digit (7-j)) = clean (i,7-j)
def Domain (x : List Nat) := x.Nodup ∧ x ⊆ axis
def Slice (q : Cell → Bool) (s : Bool) (f : Profile → Bool) :=
  ∀ z, inside z → q z = input s f z

theorem zero_out {t : Plan} (h : depth t = 0) (a b c d : Profile) :
    outcome t a b = outcome t c d := by
  cases t <;> simp [outcome,depth] at *

theorem is_small {t : Plan} (h : depth t ≤ 1) :
    (∀ a b c, outcome t a b = outcome t a c) ∨
    (∀ a b c, outcome t a c = outcome t b c) := by
  cases t with
  | leaf v => exact Or.inl fun _ _ _ => rfl
  | askA f k =>
    left; intro a b c
    apply zero_out (t:=k (f a))
    rw [depth] at h
    cases f a <;> omega
  | askB f k =>
    right; intro a b c
    apply zero_out (t:=k (f c))
    rw [depth] at h
    cases f c <;> omega

theorem short {t : Plan} {x : List Nat} (domain : Domain x)
    (ok : Good t x) (h : depth t ≤ 1) : x.length ≤ 1 := by
  have diag : axis.all (fun i => clean (comp i)) = true := by decide +kernel
  have cross : axis.all (fun i => axis.all (fun j =>
    !(clean (i,7-j) && clean (j,7-i)) || decide (i = j))) = true := by decide +kernel
  have yes (i : Nat) (m : i ∈ x) : outcome t (digit i) (digit (7-i)) = true :=
    (ok i m i m).trans (List.all_eq_true.mp diag i (domain.2 m))
  have same (i j : Nat) (m : i ∈ x) (n : j ∈ x) : clean (i,7-j) = true := by
    rw [←ok i m j n]
    rcases is_small h with left|right
    · exact (left _ _ _).trans (yes i m)
    · exact (right _ _ _).trans (yes j n)
  have uniq (i j : Nat) (m : i ∈ x) (n : j ∈ x) : i = j := by
    have q := List.all_eq_true.mp (List.all_eq_true.mp cross i (domain.2 m)) j (domain.2 n)
    simpa [same i j m n,same j i n m] using q
  match x with
  | [] => decide
  | i::xs =>
    have sub : i::xs ⊆ [i] := fun j m => List.mem_singleton.mpr
      (uniq j i m List.mem_cons_self)
    exact domain.1.length_le_of_subset sub

theorem insideComp {i : Nat} (a : i ∈ axis) : inside (comp i) := by
  have z := axis_lt.mp a
  exact ⟨a,axis_lt.mpr (show 7-i<8 by omega)⟩

theorem domPart {x : List Nat} (h : Domain x) (q : Cell → Bool) (v : Bool) :
    Domain (part q v x) :=
  ⟨h.1.sublist List.filter_sublist, fun _ m => h.2 (List.mem_filter.mp m).1⟩

theorem sizes (q : Cell → Bool) (x : List Nat) :
    (part q true x).length + (part q false x).length = x.length := by
  unfold part
  induction x with
  | nil => rfl
  | cons i x ih =>
    cases e : q (comp i) <;> simp only [List.filter_cons,e] <;> simp_all <;> omega

theorem follows {s : Bool} {f : Profile → Bool} {k : Bool → Plan} {x : List Nat}
    (domain : Domain x) (ok : Good (node s f k) x) {q : Cell → Bool} (l : Slice q s f)
    (v : Bool) : Good (k v) (part q v x) := by
  intro i m j n
  obtain ⟨hi,a⟩ := List.mem_filter.mp m
  obtain ⟨hj,b⟩ := List.mem_filter.mp n
  have g := ok i hi j hj
  have r := (l _ (insideComp (domain.2 hi))).symm.trans (eq_of_beq a)
  have c := (l _ (insideComp (domain.2 hj))).symm.trans (eq_of_beq b)
  cases s
  · change f (digit (7-j)) = v at c
    change outcome (k (f (digit (7-j)))) _ _ = _ at g
    rw [c] at g
    exact g
  · change f (digit i) = v at r
    change outcome (k (f (digit i))) _ _ = _ at g
    rw [r] at g
    exact g

theorem below {s : Bool} {f : Profile → Bool} {k : Bool → Plan} {d : Nat}
    (h : depth (node s f k) ≤ d+1) (v : Bool) : depth (k v) ≤ d := by
  cases s <;> cases v <;> simp only [node,depth,Bool.false_eq_true,ite_false,ite_true] at h <;> omega

-- Every possible last bit can serve at most one complementary input.
theorem capacity (d : Nat) {t : Plan} {x : List Nat} (domain : Domain x)
    (ok : Good t x) (h : depth t ≤ d+1) : x.length ≤ 2^d := by
  induction d generalizing t x with
  | zero => exact short domain ok h
  | succ d ih =>
    have step (s : Bool) (f : Profile → Bool) (k : Bool → Plan)
        (works : Good (node s f k) x) (budget : depth (node s f k) ≤ d+1+1) :
        x.length ≤ 2^(d+1) := by
      have half (v : Bool) := ih (domPart domain (input s f) v)
        (follows domain works (q:=input s f) (fun _ _ => rfl) v) (below budget v)
      rw [←sizes (input s f) x,Nat.pow_succ]
      have a := half true
      have b := half false
      omega
    cases t with
    | leaf v => exact Nat.le_trans (short domain ok (by simp [depth])) (Nat.two_pow_pos _)
    | askA f k => exact step true f k ok h
    | askB f k => exact step false f k ok h

theorem read_bit {s : Bool} {f : Profile → Bool} {k : Bool → Plan} {z u : Cell}
    (e : ink (node s f k) z = ink (node s f k) u) :
    input s f z = input s f u ∧ ink (k (input s f z)) z = ink (k (input s f u)) u := by
  have pair (a b : Nat) (i j : Bool) (h : 2*a+asN i = 2*b+asN j) : i=j ∧ a=b := by
    cases i <;> cases j <;> simp [asN] at * <;> omega
  apply pair
  cases s <;> exact e

theorem rep_preserves {s : Bool} {f : Profile → Bool} {k : Bool → Plan} {gs : Pattern}
    (h : Intact (node s f k) gs) (i : Nat) :
    f (digit (rep s gs i)) = f (digit i) := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    have tail : Intact (node s f k) gs := fun _ m => h _ (List.mem_cons_of_mem _ m)
    have head := h g List.mem_cons_self
    exact (ih tail (merge s i g)).trans (by
      cases g with
      | nil => rfl
      | cons p rest =>
        rw [merge]
        split
        · rename_i e
          obtain ⟨w,m,b⟩ := List.any_eq_true.mp e
          rw [←show coord s w = i from eq_of_beq b]
          exact (read_bit (s:=s) (f:=f) (k:=k) (z:=p) (u:=w)
            ((head p List.mem_cons_self).2 w m)).1
        · rfl)

theorem listed {s : Bool} {f : Profile → Bool} {k : Bool → Plan} {gs : Pattern}
    (h : Intact (node s f k) gs) :
    ∃ m ∈ menus s gs, Slice (say s m) s f := by
  let good := fun i => f (digit i)
  let xs := (axis.map (rep s gs)).eraseDups
  refine ⟨_,List.mem_map_of_mem (pick_filter xs good),?_⟩
  intro z hz
  have m : coord s z ∈ axis := by
    cases s
    · exact hz.2
    · exact hz.1
  have l : rep s gs (coord s z) ∈ xs := List.mem_eraseDups.mpr (List.mem_map_of_mem m)
  simp [say,input,m,l,good,rep_preserves h]

theorem intactStep {s : Bool} {f : Profile → Bool} {k : Bool → Plan} {gs : Pattern}
    (h : Intact (node s f k) gs) {q : Cell → Bool} (l : Slice q s f)
    (v : Bool) : Intact (k v) (gs.filter (belongs q v)) := by
  intro g mem
  obtain ⟨hit,e⟩ := List.mem_filter.mp mem
  have block := h g hit
  cases g with
  | nil => exact fun _ m => (List.not_mem_nil m).elim
  | cons p rest =>
    have first := block p List.mem_cons_self
    have known := (l p first.1).symm.trans (show q p = v from eq_of_beq e)
    intro z mz
    have second := block z mz
    refine ⟨second.1,?_⟩
    intro u mu
    have zz := read_bit (s:=s) (f:=f) (k:=k) (first.2 z mz)
    have uu := read_bit (s:=s) (f:=f) (k:=k) (first.2 u mu)
    have same := (read_bit (s:=s) (f:=f) (k:=k) (second.2 u mu)).2
    rw [←zz.1,←uu.1,known] at same
    exact same

theorem impossible (d : Nat) {t : Plan} {x : List Nat} {gs : Pattern}
    (domain : Domain x) (ok : Good t x) (h : Intact t gs)
    (time : depth t ≤ d+3) (cert : blocked d gs x = true) : False := by
  induction d generalizing t x gs with
  | zero =>
    have small := capacity 2 domain ok time
    exact (by omega : ¬4 < x.length) (of_decide_eq_true cert)
  | succ d ih =>
    rw [blocked] at cert
    obtain ⟨tooMany,all⟩ := Bool.and_eq_true_iff.mp cert
    have many : 4 < x.length := of_decide_eq_true tooMany
    have step (s : Bool) (f : Profile → Bool) (k : Bool → Plan)
        (works : Good (node s f k) x) (whole : Intact (node s f k) gs)
        (budget : depth (node s f k) ≤ d+1+3) : False := by
      obtain ⟨m,mem,l⟩ := listed whole
      let q := say s m
      have sameAll : gs.all (same q) = true := by
        apply List.all_eq_true.mpr
        intro g mg
        have group := whole g mg
        cases g with
        | nil => rfl
        | cons p rest =>
          rw [same]
          apply List.all_eq_true.mpr
          intro z mz
          have on := group p List.mem_cons_self
          have zmem := List.mem_cons_of_mem p mz
          rw [show q z = _ from l z (group _ zmem).1,show q p = _ from l p on.1]
          exact beq_iff_eq.mpr (read_bit (s:=s) (k:=k) (f:=f) (on.2 _ zmem)).1.symm
      have active := List.all_eq_true.mp
        (List.all_eq_true.mp all s (by cases s <;> simp)) m mem
      change (!(gs.all (same q)) || [true,false].any _) = true at active
      rw [sameAll] at active
      obtain ⟨v,_,next⟩ := List.any_eq_true.mp (show [true,false].any _ = true from active)
      exact ih (domPart domain q v) (follows domain works l v) (intactStep whole l v)
        (below (d:=d+3) budget v) next
    cases t with
    | leaf v => have bound := short domain ok (by simp [depth]); omega
    | askA f k => exact step true f k ok h time
    | askB f k => exact step false f k ok h time

end SixQuestions
