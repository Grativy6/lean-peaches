import TheCallback
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback

def restore (w : Bits) : Bits := atB w 7 :: w.take 7
def possibleIds (w : Bits) : Row := Universe.filter (fun i => decide (mismatch (Protected i) (restore w) < 3))
def statusId (w : Bits) (p : Row) : Nat :=
  match p with
  | [] => 0
  | i::r => match mismatch (Protected i) (restore w) with
    | 0 => 1
    | 1 => 2
    | _ => if r.isEmpty then 3 else 4
def answers (p q : Row) : History := p.map (fun i=>q.map (fun a=>Digit (Rate i a)))
def claim (w : Bits) (n : Nat) (p q : Row) (a : History) (v : Row) :=
  w.length=8 ∧ possibleIds w=p ∧ statusId w p=n ∧
  Legal q ∧ q.length=p.length-1 ∧ CanAsk p q ∧ answers p q=a ∧ p.map KeyReply=v

private theorem certify (w : Bits) (n : Nat) (p q : Row) (a : History) (v : Row)
    (s : w.length=8) (h : possibleIds w=p) (b : statusId w p=n)
    (l : q.all (fun j => decide (1≤j ∧ j≤7))=true) (k : q.length=p.length-1)
    (u : Separates p q=true) (c : answers p q=a) (d : p.map KeyReply=v) :
    claim w n p q a v := by
  refine ⟨s,h,b,?_,k,(decision_law p q).mp u,c,d⟩
  intro j mem
  exact (show 1≤j ∧ j≤7 from of_decide_eq_true (List.all_eq_true.mp l j mem))
theorem case_0 : claim [false, true, true, false, true, true, false, false] 4 [0, 2, 3] [1, 2] [[0, 1], [1, 1], [0, 0]] [2, 1, 0] := by
  exact certify [false, true, true, false, true, true, false, false] 4 [0, 2, 3] [1, 2] [[0, 1], [1, 1], [0, 0]] [2, 1, 0] rfl rfl rfl rfl rfl rfl rfl rfl
