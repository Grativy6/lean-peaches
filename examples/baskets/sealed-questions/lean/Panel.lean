import ColorCover

namespace Panel
open Candidates Inspect SmallMessages LocalTalk ColorCover
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


def item (xs : List Nat) (i : Nat) := xs[i]?.getD 0
def fiveIds := [0,1,2,3,4]
def ten := [0,1,2,3,4,5,6,7,8,9]
def four := [0,1,2,3]
def star (i : Nat) := ([[0,1,2,3],[0,4,5,6],[1,4,7,8],[2,5,7,9],[3,6,8,9]] : List (List Nat))[i]?.getD []

def fresh : List Nat → Bool
  | [] => true
  | a::xs => !(xs.contains a) && fresh xs
def rearr (xs ys : List Nat) :=
  (fresh xs && fresh ys) && ((xs.all (fun x => ys.contains x)) && (ys.all (fun y => xs.contains y)))

theorem has_law (xs : List Nat) (i : Nat) : xs.contains i=true ↔ i∈xs := by simp

theorem fresh_law (xs : List Nat) (h : fresh xs=true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    simp [fresh] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩
theorem rearr_law (xs ys : List Nat) (h : rearr xs ys=true) : xs.Perm ys := by
  simp [rearr] at h
  exact (List.perm_ext_iff_of_nodup (fresh_law _ h.1.1) (fresh_law _ h.1.2)).mpr
    (fun i => ⟨h.2.1 i,h.2.2 i⟩)

-- The five names represent possible teams. An edge represents the one
-- observer record that is available in both endpoint teams.
def Fan (u : Nat) (g : Nat → Code) (r : Nat → Nat) :=
  ∀ i, i∈fiveIds → g i∈choices u none ∧ ((star i).map r).Perm (rows (g i)) ∧
    ∀ j, j∈fiveIds → g i=g j → i=j

def name (u i : Nat) := (choices u none)[i]?.getD (0,0)
def edge (u k : Nat) :=
  let vs := ([(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] : List Code)[k]?.getD (0,0)
  (name u vs.1).2 ||| (name u vs.2).2
def chart (u : Nat) := fiveIds.all fun i =>
  ((choices u none).contains (name u i) && rearr ((star i).map (edge u)) (rows (name u i))) &&
  fiveIds.all fun j => !(name u i == name u j) || i==j

theorem chart_table_law : quartets.all (fun t => multiplicity t.1 != 5 || chart t.1) = true := by
  decide +kernel

theorem same_law (t s : Code) : sameCode t s=true ↔ t=s := by
  cases t; cases s; simp [sameCode]

theorem chart_law (u : Nat) (h : multiplicity u=5) : Fan u (name u) (edge u) := by
  have k := (bare_law u).trans h
  have mem : ∃ t, t∈choices u none := by
    generalize choices u none = ts at k ⊢
    cases ts with
    | nil => simp at k
    | cons a ts => exact ⟨a,List.mem_cons_self⟩
  obtain ⟨t,it⟩ := mem
  obtain ⟨m,e,_⟩ := (choices_law _ _ _).mp it
  have v := List.all_eq_true.mp chart_table_law t m
  simp only [e,h,bne_self_eq_false,Bool.false_or] at v
  intro i hi
  have a := List.all_eq_true.mp v i hi
  simp at a
  refine ⟨a.1.1,rearr_law _ _ a.1.2,?_⟩
  intro j hj z
  have p := a.2 j hj
  simp [z] at p
  exact p

def relabel (v e : List Nat) := fiveIds.all fun i =>
  ((fiveIds.contains (item v i)) && rearr ((star i).map (item e)) (star (item v i))) &&
    fiveIds.all fun j => !(item v i == item v j) || i==j

theorem relabel_law {u : Nat} {g : Nat → Code} {r : Nat → Nat} (F : Fan u g r)
    (v e : List Nat) (h : relabel v e=true) :
    Fan u (fun i => g (item v i)) (fun i => r (item e i)) := by
  have z (i : Nat) (a : i∈fiveIds) := List.all_eq_true.mp h i a
  simp at z
  intro i a
  have k := z i a
  obtain ⟨m,p,b⟩ := F _ k.1.1
  refine ⟨m,?_,?_⟩
  · have q := ((rearr_law _ _ k.1.2).map r).trans p
    simpa only [List.map_map,Function.comp_def] using q
  intro j hj eq
  have same := b _ (z j hj).1.1 eq
  have l := k.2 j hj
  simp [same] at l
  exact l

abbrev Scene := Nat × List Nat
def deck : List Scene := [
  (0,[0,1,2,3]),
  (0,[0,1,3,2]),
  (0,[0,2,1,3]),
  (0,[0,2,3,1]),
  (0,[0,3,1,2]),
  (0,[0,3,2,1]),
  (0,[1,0,2,3]),
  (0,[1,0,3,2]),
  (0,[1,2,0,3]),
  (0,[1,2,3,0]),
  (0,[1,3,0,2]),
  (0,[1,3,2,0]),
  (0,[2,0,1,3]),
  (0,[2,0,3,1]),
  (0,[2,1,0,3]),
  (0,[2,1,3,0]),
  (0,[2,3,0,1]),
  (0,[2,3,1,0]),
  (0,[3,0,1,2]),
  (0,[3,0,2,1]),
  (0,[3,1,0,2]),
  (0,[3,1,2,0]),
  (0,[3,2,0,1]),
  (0,[3,2,1,0]),
  (1,[0,4,5,6]),
  (1,[0,4,6,5]),
  (1,[0,5,4,6]),
  (1,[0,5,6,4]),
  (1,[0,6,4,5]),
  (1,[0,6,5,4]),
  (1,[4,0,5,6]),
  (1,[4,0,6,5]),
  (1,[4,5,0,6]),
  (1,[4,5,6,0]),
  (1,[4,6,0,5]),
  (1,[4,6,5,0]),
  (1,[5,0,4,6]),
  (1,[5,0,6,4]),
  (1,[5,4,0,6]),
  (1,[5,4,6,0]),
  (1,[5,6,0,4]),
  (1,[5,6,4,0]),
  (1,[6,0,4,5]),
  (1,[6,0,5,4]),
  (1,[6,4,0,5]),
  (1,[6,4,5,0]),
  (1,[6,5,0,4]),
  (1,[6,5,4,0]),
  (2,[1,4,7,8]),
  (2,[1,4,8,7]),
  (2,[1,7,4,8]),
  (2,[1,7,8,4]),
  (2,[1,8,4,7]),
  (2,[1,8,7,4]),
  (2,[4,1,7,8]),
  (2,[4,1,8,7]),
  (2,[4,7,1,8]),
  (2,[4,7,8,1]),
  (2,[4,8,1,7]),
  (2,[4,8,7,1]),
  (2,[7,1,4,8]),
  (2,[7,1,8,4]),
  (2,[7,4,1,8]),
  (2,[7,4,8,1]),
  (2,[7,8,1,4]),
  (2,[7,8,4,1]),
  (2,[8,1,4,7]),
  (2,[8,1,7,4]),
  (2,[8,4,1,7]),
  (2,[8,4,7,1]),
  (2,[8,7,1,4]),
  (2,[8,7,4,1]),
  (3,[2,5,7,9]),
  (3,[2,5,9,7]),
  (3,[2,7,5,9]),
  (3,[2,7,9,5]),
  (3,[2,9,5,7]),
  (3,[2,9,7,5]),
  (3,[5,2,7,9]),
  (3,[5,2,9,7]),
  (3,[5,7,2,9]),
  (3,[5,7,9,2]),
  (3,[5,9,2,7]),
  (3,[5,9,7,2]),
  (3,[7,2,5,9]),
  (3,[7,2,9,5]),
  (3,[7,5,2,9]),
  (3,[7,5,9,2]),
  (3,[7,9,2,5]),
  (3,[7,9,5,2]),
  (3,[9,2,5,7]),
  (3,[9,2,7,5]),
  (3,[9,5,2,7]),
  (3,[9,5,7,2]),
  (3,[9,7,2,5]),
  (3,[9,7,5,2]),
  (4,[3,6,8,9]),
  (4,[3,6,9,8]),
  (4,[3,8,6,9]),
  (4,[3,8,9,6]),
  (4,[3,9,6,8]),
  (4,[3,9,8,6]),
  (4,[6,3,8,9]),
  (4,[6,3,9,8]),
  (4,[6,8,3,9]),
  (4,[6,8,9,3]),
  (4,[6,9,3,8]),
  (4,[6,9,8,3]),
  (4,[8,3,6,9]),
  (4,[8,3,9,6]),
  (4,[8,6,3,9]),
  (4,[8,6,9,3]),
  (4,[8,9,3,6]),
  (4,[8,9,6,3]),
  (4,[9,3,6,8]),
  (4,[9,3,8,6]),
  (4,[9,6,3,8]),
  (4,[9,6,8,3]),
  (4,[9,8,3,6]),
  (4,[9,8,6,3])]
def world (i : Nat) := deck[i]?.getD (5,[])
def head (i : Nat) := (world i).1
def see (i j : Nat) := item (world i).2 j
def legal (i : Nat) := fiveIds.contains (head i) && rearr (world i).2 (star (head i))
theorem deck_law : (List.range 120).all legal=true := by decide +kernel
theorem world_law (i : Nat) (k : i<120) :
    head i∈fiveIds ∧ (world i).2.Perm (star (head i)) := by
  have z := List.all_eq_true.mp deck_law i (List.mem_range.mpr k)
  simp [legal] at z
  exact ⟨z.1,rearr_law _ _ z.2⟩

def place (r : Nat → Nat) (w slots : List Nat) :=
  slots.map (fun j => r (item w j))

theorem place_law (r : Nat → Nat) (w slots : List Nat) (p : w.length=4) (s : slots.Perm four) :
    (place r w slots).Perm (w.map r) := by
  have a := s.map (fun j => r (item w j))
  rcases w with _|⟨a1,_|⟨a2,_|⟨a3,_|⟨a4,_|⟨x,xs⟩⟩⟩⟩⟩
  all_goals try simp at p
  exact a

theorem seat_law (r : Nat → Nat) (w slots : List Nat) (s : slots.Perm four) (j : Seat) :
    atSeat j (place r w slots) = r (item w (atSeat j slots)) := by
  have p : slots.length=4 := s.length_eq
  rcases slots with _|⟨a1,_|⟨a2,_|⟨a3,_|⟨a4,_|⟨x,xs⟩⟩⟩⟩⟩
  all_goals try simp at p
  cases j <;> rfl
end Panel
