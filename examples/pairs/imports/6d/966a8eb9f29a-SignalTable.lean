import ThreeAnswers

noncomputable section
namespace Signal
open Window.Spill
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

abbrev Point := Nat × Nat
def keys := [11,14,27,29,46,91,123]
def cut : Nat → Nat
  | 11 => 16
  | 14 => 12
  | 27 => 17
  | 29 => 20
  | 46 => 12
  | 91 => 17
  | 123 => 17
  | _ => 0

def line : Nat → List Nat
  | 11 => prefix11 ++ [2160]
  | 14 => prefix14 ++ [60]
  | 27 => prefix27 ++ [8932]
  | 29 => prefix29 ++ [308]
  | 46 => prefix46 ++ [1224]
  | 91 => prefix91 ++ [47952]
  | 123 => prefix123 ++ [62244]
  | _ => []

def stop (x : Point) : Point := (x.1,min x.2 (cut x.1))
def level (x : Point) : Nat := (line x.1)[x.2]?.getD 0
def after (x : Point) (j : Nat) := level (stop (x.1,x.2+j))
def valid (x : Point) := seven x.1 ∧ x.2≤cut x.1
def early (x : Point) := x.2<cut x.1
def records := keys.flatMap (fun k => (List.range (cut k+1)).map (fun i => (k,i)))

def wires : List (Point × Point) := [
    ((11,0),(14,0)),
    ((11,1),(14,1)),
    ((11,5),(29,2)),
    ((11,6),(29,3)),
    ((11,9),(11,10)),
    ((11,11),(11,12)),
    ((11,13),(11,14)),
    ((14,3),(46,0)),
    ((14,5),(27,2)),
    ((14,6),(14,7)),
    ((14,8),(14,9)),
    ((14,10),(14,11)),
    ((14,10),(91,1)),
    ((14,11),(91,1)),
    ((27,0),(29,0)),
    ((27,1),(29,1)),
    ((27,6),(29,7)),
    ((27,12),(27,13)),
    ((27,14),(27,15)),
    ((29,6),(91,2)),
    ((29,8),(29,9)),
    ((29,10),(29,11)),
    ((29,12),(29,13)),
    ((29,14),(29,15)),
    ((29,16),(29,17)),
    ((29,18),(29,19)),
    ((46,9),(46,11)),
    ((91,0),(123,0)),
    ((91,14),(91,15))]

def touch (x y : Point) : Bool :=
  decide (x=y ∨ (x,y)∈wires ∨ (y,x)∈wires ∨
    (x=(14,12) ∧ y=(46,1)) ∨ (y=(14,12) ∧ x=(46,1)))

theorem covered : records.all (fun x => records.all (fun y =>
    !(level x == level y) || touch x y))=true := by decide +kernel

def test (x y : Point) : Bool :=
  decide (x.1∈keys ∧ x.2<cut x.1 ∧ y.1∈keys ∧ y.2<cut y.1 ∧
    level x=level y ∧ (after x 1≠after y 1 ∨ after x 2≠after y 2))

theorem examples : wires.all (fun e => test e.1 e.2)=true := by decide +kernel

theorem inventory (k : Nat) : k∈keys ↔ seven k := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false,seven]
  tauto

theorem member (x : Point) : x∈records ↔ valid x := by
  rcases x with ⟨k,i⟩
  simp [records,inventory,valid]

theorem actual {k b c : Nat} {xs : List Nat} (T : RowTable k xs c)
    (L : cut k=xs.length) (M : line k=xs++[c]) : seen k b=level (stop (k,b)) := by
  simp only [T b,level,stop,L,M]
  by_cases B : b<xs.length
  · rw [ite_eq_left B,min_eq_left B.le,List.getElem?_append_left B]
  · rw [ite_eq_right B,min_eq_right (by omega),List.getElem?_append_right (by omega)]
    simp

theorem knows {k} (K : seven k) (b : Nat) : seen k b=level (stop (k,b)) := by
  rcases K with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact actual rows11 rfl rfl
  · exact actual rows14 rfl rfl
  · exact actual rows29 rfl rfl
  · exact actual rows46 rfl rfl
  · exact actual rows27 rfl rfl
  · exact actual rows91 rfl rfl
  · exact actual rows123 rfl rfl

theorem edge {x y : Point} (E : (x,y)∈wires) :
    seven x.1 ∧ early x ∧ seven y.1 ∧ early y ∧ seen x.1 x.2=seen y.1 y.2 ∧
      ∃ j,seen x.1 (x.2+j)≠seen y.1 (y.2+j) := by
  have A := of_decide_eq_true ((List.all_eq_true.mp examples) _ E)
  change x.1∈keys ∧ x.2<cut x.1 ∧ y.1∈keys ∧ y.2<cut y.1 ∧
    level x=level y ∧ (after x 1≠after y 1 ∨ after x 2≠after y 2) at A
  obtain ⟨I,L,J,U,S,N⟩ := A
  have K := (inventory _).mp I
  have T := (inventory _).mp J
  refine ⟨K,L,T,U,?_,?_⟩
  · rw [knows K,knows T]
    simpa only [stop,min_eq_left L.le,min_eq_left U.le] using S
  · rcases N with F|F
    · exact ⟨1, by rw [knows K,knows T]; exact F⟩
    · exact ⟨2, by rw [knows K,knows T]; exact F⟩

theorem alternatives {x y : Point} (X : valid x) (Y : valid y) (E : level x=level y) :
    x=y ∨ (x,y)∈wires ∨ (y,x)∈wires ∨
      (x=(14,12) ∧ y=(46,1)) ∨ (y=(14,12) ∧ x=(46,1)) := by
  have T := List.all_eq_true.mp (List.all_eq_true.mp covered _ ((member _).mpr X)) _ ((member _).mpr Y)
  simpa [E,touch] using T

theorem tail (b : Nat) (L : 12≤b) : seen 14 b=seen 46 1 ∧ seen 14 (b+1)≠seen 46 (1+1) := by
  rw [rows14,rows14,rows46,rows46,ite_eq_right (show ¬b<prefix14.length by
    change ¬b<12;omega),ite_eq_right (show ¬b+1<prefix14.length by change ¬b+1<12;omega)]
  decide

end Signal
