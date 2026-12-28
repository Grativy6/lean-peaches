import FiveFaces
open RunNames BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

def labels : Row := [1,2,3,4,5,6,7]
def pairs : History := labels.flatMap fun x =>
  (labels.filter (fun y => decide (x<y))).map fun y => [x,y]
def triples : History := pairs.flatMap fun p =>
  (labels.filter (fun z => decide (label p 1<z))).map fun z => p++[z]
def readBits (which s : Row) :=
  which.foldl (fun z w => 2*z+label s (7-w)) 0
def cells (v : History) (r : Row) :=
  let coded := v.map (readBits r)
  (List.range (2^r.length)).map (hits coded)
def links (v : History) := pairs.filter (fun p => (cells v p).all (fun n=>decide (n=2)))
def faces (v : History) := triples.filter (fun p => (cells v p).all (fun n=>decide (n=1)))
def openTable (v : History) :=
  pairs.all (fun p => (cells v p).all (fun n=>decide (0<n)))
def mirrored (v : History) :=
  (List.range 4).all fun i => labels.all fun j =>
    decide (label (v[i]?.getD []) (7-j)+label (v[7-i]?.getD []) (7-j)=1)
def tag (v : History) (l f : History) (a b : Bool) :=
  mirrored v=a ∧ openTable v=b ∧ links v=l ∧ faces v=f
def signal (v : History) (r : Row) :=
  v.map (fun s => (r.map (fun i=>label s (7-i))).sum%2)
def extra (a : Nat) := Universe.map (fun i=>Digit (Answer a i))
def fixable (v : History) (r : Row) (h y : Nat) (g digit : Row) :=
  Render r=v ∧ SheetOK r ∧ Missing r h ∧
  g.length=3 ∧ g∈faces v ∧ signal v g=digit ∧ digit=extra y ∧
  Perfect (y::r) ∧ (∀ x, x<16 → (Perfect (x::r) ↔ x=h ∨ x=15-h))

private theorem certify (v : History) (l f : History) (a b : Bool)
    (p : mirrored v=a) (q : openTable v=b) (k : links v=l) (d : faces v=f) :
    tag v l f a b := ⟨p,q,k,d⟩

private theorem receipt (v : History) (r : Row) (h y : Nat) (g digit : Row)
    (e : Render r=v) (s : decide (r.length=7)=true)
    (k : r.all (fun t => decide (t<16))=true)
    (f : AllPairs r=true) (i : decide (h<8)=true)
    (d : bagTest (Basis r) (OtherKeys h)=true)
    (w : decide (y<16)=true) (j : Key y=h)
    (g3 : g.length=3) (incl : (faces v).contains g=true)
    (val : signal v g=digit) (ck : digit=extra y) :
    fixable v r h y g digit := by
  simp only [List.all_eq_true,decide_eq_true_eq] at k
  have m : Missing r h := ⟨show h<8 from of_decide_eq_true i,(equality_law _ _).mp d⟩
  have ok : SheetOK r := ⟨show r.length=7 from of_decide_eq_true s,k,(keys_law _ k).mp f⟩
  have t := (repair_law r h y m (show y<16 from of_decide_eq_true w)).mpr j
  refine ⟨e,ok,m,g3,List.contains_iff_mem.mp incl,val,ck,t,?_⟩
  intro x p
  exact (repair_law _ _ x m p).trans (two_choices_law _ _ p m.1)
def archive0 : History := [[0, 0, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0, 1]]
theorem case_0 : tag archive0 [[1, 2], [1, 4], [1, 7], [2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[1, 2, 4], [1, 2, 7], [1, 4, 7], [2, 4, 7], [3, 5, 6]] true true := by
  exact certify archive0 [[1, 2], [1, 4], [1, 7], [2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[1, 2, 4], [1, 2, 7], [1, 4, 7], [2, 4, 7], [3, 5, 6]] true true rfl rfl rfl rfl
theorem parity_0 : fixable archive0 [0, 7, 11, 12, 13, 10, 6] 1 1 [3, 5, 6] [0, 0, 0, 1, 0, 1, 1, 1] := by
  exact receipt archive0 [0, 7, 11, 12, 13, 10, 6] 1 1 [3, 5, 6] [0, 0, 0, 1, 0, 1, 1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def archive1 : History := [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 1], [1, 0, 1, 1, 1, 1, 0], [1, 1, 0, 1, 1, 0, 1], [1, 1, 1, 0, 0, 1, 1], [1, 1, 1, 0, 1, 0, 0]]
theorem case_1 : tag archive1 [[1, 2], [1, 4], [1, 7], [2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[1, 2, 4], [1, 2, 7], [1, 4, 7], [2, 4, 7], [3, 5, 6]] true true := by
  exact certify archive1 [[1, 2], [1, 4], [1, 7], [2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[1, 2, 4], [1, 2, 7], [1, 4, 7], [2, 4, 7], [3, 5, 6]] true true rfl rfl rfl rfl
theorem parity_1 : fixable archive1 [0, 1, 2, 12, 4, 10, 9] 7 7 [3, 5, 6] [0, 1, 1, 1, 0, 0, 0, 1] := by
  exact receipt archive1 [0, 1, 2, 12, 4, 10, 9] 7 7 [3, 5, 6] [0, 1, 1, 1, 0, 0, 0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def archive2 : History := [[0, 0, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0, 1]]
theorem case_2 : tag archive2 [[1, 2], [1, 4], [1, 7], [2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[1, 2, 4], [1, 2, 7], [1, 4, 7], [2, 4, 7], [3, 5, 6]] true true := by
  exact certify archive2 [[1, 2], [1, 4], [1, 7], [2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[1, 2, 4], [1, 2, 7], [1, 4, 7], [2, 4, 7], [3, 5, 6]] true true rfl rfl rfl rfl
theorem parity_2 : fixable archive2 [0, 7, 11, 12, 13, 10, 6] 1 1 [3, 5, 6] [0, 0, 0, 1, 0, 1, 1, 1] := by
  exact receipt archive2 [0, 7, 11, 12, 13, 10, 6] 1 1 [3, 5, 6] [0, 0, 0, 1, 0, 1, 1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def archive3 : History := [[0, 0, 1, 0, 1, 1, 0], [0, 0, 1, 1, 0, 0, 1], [0, 1, 0, 0, 1, 0, 1], [0, 1, 1, 1, 1, 0, 0], [1, 0, 0, 0, 0, 1, 1], [1, 0, 1, 1, 0, 1, 0], [1, 1, 0, 0, 1, 1, 0], [1, 1, 0, 1, 0, 0, 1]]
theorem case_3 : tag archive3 [[1, 4], [1, 6], [1, 7], [2, 3], [2, 5], [3, 5], [4, 6], [4, 7], [6, 7]] [[1, 4, 6], [1, 4, 7], [1, 6, 7], [2, 3, 5], [4, 6, 7]] true true := by
  exact certify archive3 [[1, 4], [1, 6], [1, 7], [2, 3], [2, 5], [3, 5], [4, 6], [4, 7], [6, 7]] [[1, 4, 6], [1, 4, 7], [1, 6, 7], [2, 3, 5], [4, 6, 7]] true true rfl rfl rfl rfl
theorem parity_3 : fixable archive3 [0, 3, 13, 5, 11, 8, 6] 1 14 [2, 3, 5] [1, 1, 1, 0, 1, 0, 0, 0] := by
  exact receipt archive3 [0, 3, 13, 5, 11, 8, 6] 1 14 [2, 3, 5] [1, 1, 1, 0, 1, 0, 0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def archive4 : History := [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0], [0, 1, 1, 0, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0, 1], [1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]]
theorem case_4 : tag archive4 [[1, 4], [1, 6], [1, 7], [2, 3], [2, 5], [3, 5], [4, 6], [4, 7], [6, 7]] [[1, 4, 6], [1, 4, 7], [1, 6, 7], [2, 3, 5], [4, 6, 7]] true true := by
  exact certify archive4 [[1, 4], [1, 6], [1, 7], [2, 3], [2, 5], [3, 5], [4, 6], [4, 7], [6, 7]] [[1, 4, 6], [1, 4, 7], [1, 6, 7], [2, 3, 5], [4, 6, 7]] true true rfl rfl rfl rfl
theorem parity_4 : fixable archive4 [0, 3, 1, 6, 4, 7, 5] 2 2 [2, 3, 5] [0, 0, 1, 0, 1, 0, 1, 1] := by
  exact receipt archive4 [0, 3, 1, 6, 4, 7, 5] 2 2 [2, 3, 5] [0, 0, 1, 0, 1, 0, 1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def archive5 : History := [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1], [0, 0, 1, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1], [1, 1, 0, 0, 1, 1, 0], [1, 1, 1, 1, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]]
theorem case_5 : tag archive5 [[1, 2], [1, 4], [1, 7], [2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[1, 2, 4], [1, 2, 7], [1, 4, 7], [2, 4, 7], [3, 5, 6]] true true := by
  exact certify archive5 [[1, 2], [1, 4], [1, 7], [2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[1, 2, 4], [1, 2, 7], [1, 4, 7], [2, 4, 7], [3, 5, 6]] true true rfl rfl rfl rfl
theorem parity_5 : fixable archive5 [0, 1, 2, 3, 4, 5, 6] 7 7 [3, 5, 6] [0, 1, 1, 1, 0, 0, 0, 1] := by
  exact receipt archive5 [0, 1, 2, 3, 4, 5, 6] 7 7 [3, 5, 6] [0, 1, 1, 1, 0, 0, 0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def archive6 : History := [[0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0, 1]]
theorem case_6 : tag archive6 [[2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[2, 4, 7], [3, 5, 6]] false true := by
  exact certify archive6 [[2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[2, 4, 7], [3, 5, 6]] false true rfl rfl rfl rfl
def archive7 : History := [[0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 1, 1, 0, 0], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 0, 1, 1], [1, 1, 0, 0, 0, 0, 0]]
theorem case_7 : tag archive7 [[1, 4], [1, 7], [2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[1, 4, 7], [2, 4, 7], [3, 5, 6]] true false := by
  exact certify archive7 [[1, 4], [1, 7], [2, 4], [2, 7], [3, 5], [3, 6], [4, 7], [5, 6]] [[1, 4, 7], [2, 4, 7], [3, 5, 6]] true false rfl rfl rfl rfl
