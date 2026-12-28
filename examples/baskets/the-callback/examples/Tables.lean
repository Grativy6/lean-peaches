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
theorem case_0 : claim [false, false, false, false, false, false, false, false] 0 [] [] [] [] := by
  exact certify [false, false, false, false, false, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_1 : claim [false, false, false, false, false, false, false, true] 0 [] [] [] [] := by
  exact certify [false, false, false, false, false, false, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_2 : claim [false, false, false, false, false, false, true, false] 0 [] [] [] [] := by
  exact certify [false, false, false, false, false, false, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_3 : claim [false, false, false, false, false, false, true, true] 3 [7] [] [[]] [2] := by
  exact certify [false, false, false, false, false, false, true, true] 3 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_4 : claim [false, false, false, false, false, true, false, false] 0 [] [] [] [] := by
  exact certify [false, false, false, false, false, true, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_5 : claim [false, false, false, false, false, true, false, true] 3 [6] [] [[]] [3] := by
  exact certify [false, false, false, false, false, true, false, true] 3 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_6 : claim [false, false, false, false, false, true, true, false] 4 [2, 4] [4] [[0], [1]] [1, 0] := by
  exact certify [false, false, false, false, false, true, true, false] 4 [2, 4] [4] [[0], [1]] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_7 : claim [false, false, false, false, false, true, true, true] 0 [] [] [] [] := by
  exact certify [false, false, false, false, false, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_8 : claim [false, false, false, false, true, false, false, false] 0 [] [] [] [] := by
  exact certify [false, false, false, false, true, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_9 : claim [false, false, false, false, true, false, false, true] 4 [3, 5] [4] [[0], [1]] [0, 1] := by
  exact certify [false, false, false, false, true, false, false, true] 4 [3, 5] [4] [[0], [1]] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_10 : claim [false, false, false, false, true, false, true, false] 3 [1] [] [[]] [3] := by
  exact certify [false, false, false, false, true, false, true, false] 3 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_11 : claim [false, false, false, false, true, false, true, true] 0 [] [] [] [] := by
  exact certify [false, false, false, false, true, false, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_12 : claim [false, false, false, false, true, true, false, false] 3 [0] [] [[]] [2] := by
  exact certify [false, false, false, false, true, true, false, false] 3 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_13 : claim [false, false, false, false, true, true, false, true] 0 [] [] [] [] := by
  exact certify [false, false, false, false, true, true, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_14 : claim [false, false, false, false, true, true, true, false] 0 [] [] [] [] := by
  exact certify [false, false, false, false, true, true, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_15 : claim [false, false, false, false, true, true, true, true] 0 [] [] [] [] := by
  exact certify [false, false, false, false, true, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_16 : claim [false, false, false, true, false, false, false, false] 0 [] [] [] [] := by
  exact certify [false, false, false, true, false, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_17 : claim [false, false, false, true, false, false, false, true] 3 [5] [] [[]] [1] := by
  exact certify [false, false, false, true, false, false, false, true] 3 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_18 : claim [false, false, false, true, false, false, true, false] 4 [1, 4] [2] [[0], [1]] [3, 0] := by
  exact certify [false, false, false, true, false, false, true, false] 4 [1, 4] [2] [[0], [1]] [3, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_19 : claim [false, false, false, true, false, false, true, true] 0 [] [] [] [] := by
  exact certify [false, false, false, true, false, false, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_20 : claim [false, false, false, true, false, true, false, false] 4 [0, 4] [1] [[0], [1]] [2, 0] := by
  exact certify [false, false, false, true, false, true, false, false] 4 [0, 4] [1] [[0], [1]] [2, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_21 : claim [false, false, false, true, false, true, false, true] 0 [] [] [] [] := by
  exact certify [false, false, false, true, false, true, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_22 : claim [false, false, false, true, false, true, true, false] 2 [4] [] [[]] [0] := by
  exact certify [false, false, false, true, false, true, true, false] 2 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_23 : claim [false, false, false, true, false, true, true, true] 3 [4] [] [[]] [0] := by
  exact certify [false, false, false, true, false, true, true, true] 3 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_24 : claim [false, false, false, true, true, false, false, false] 4 [0, 1, 5] [1, 2] [[0, 1], [1, 0], [0, 0]] [2, 3, 1] := by
  exact certify [false, false, false, true, true, false, false, false] 4 [0, 1, 5] [1, 2] [[0, 1], [1, 0], [0, 0]] [2, 3, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_25 : claim [false, false, false, true, true, false, false, true] 2 [5] [] [[]] [1] := by
  exact certify [false, false, false, true, true, false, false, true] 2 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_26 : claim [false, false, false, true, true, false, true, false] 2 [1] [] [[]] [3] := by
  exact certify [false, false, false, true, true, false, true, false] 2 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_27 : claim [false, false, false, true, true, false, true, true] 4 [1, 5] [1] [[1], [0]] [3, 1] := by
  exact certify [false, false, false, true, true, false, true, true] 4 [1, 5] [1] [[1], [0]] [3, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_28 : claim [false, false, false, true, true, true, false, false] 2 [0] [] [[]] [2] := by
  exact certify [false, false, false, true, true, true, false, false] 2 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_29 : claim [false, false, false, true, true, true, false, true] 4 [0, 5] [2] [[1], [0]] [2, 1] := by
  exact certify [false, false, false, true, true, true, false, true] 4 [0, 5] [2] [[1], [0]] [2, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_30 : claim [false, false, false, true, true, true, true, false] 4 [0, 1, 4] [1, 2] [[0, 1], [1, 0], [1, 1]] [2, 3, 0] := by
  exact certify [false, false, false, true, true, true, true, false] 4 [0, 1, 4] [1, 2] [[0, 1], [1, 0], [1, 1]] [2, 3, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_31 : claim [false, false, false, true, true, true, true, true] 0 [] [] [] [] := by
  exact certify [false, false, false, true, true, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_32 : claim [false, false, true, false, false, false, false, false] 0 [] [] [] [] := by
  exact certify [false, false, true, false, false, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_33 : claim [false, false, true, false, false, false, false, true] 4 [3, 6] [2] [[0], [1]] [0, 3] := by
  exact certify [false, false, true, false, false, false, false, true] 4 [3, 6] [2] [[0], [1]] [0, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_34 : claim [false, false, true, false, false, false, true, false] 3 [2] [] [[]] [1] := by
  exact certify [false, false, true, false, false, false, true, false] 3 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_35 : claim [false, false, true, false, false, false, true, true] 0 [] [] [] [] := by
  exact certify [false, false, true, false, false, false, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_36 : claim [false, false, true, false, false, true, false, false] 4 [0, 2, 6] [1, 3] [[0, 1], [1, 0], [0, 0]] [2, 1, 3] := by
  exact certify [false, false, true, false, false, true, false, false] 4 [0, 2, 6] [1, 3] [[0, 1], [1, 0], [0, 0]] [2, 1, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_37 : claim [false, false, true, false, false, true, false, true] 2 [6] [] [[]] [3] := by
  exact certify [false, false, true, false, false, true, false, true] 2 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_38 : claim [false, false, true, false, false, true, true, false] 2 [2] [] [[]] [1] := by
  exact certify [false, false, true, false, false, true, true, false] 2 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_39 : claim [false, false, true, false, false, true, true, true] 4 [2, 6] [1] [[1], [0]] [1, 3] := by
  exact certify [false, false, true, false, false, true, true, true] 4 [2, 6] [1] [[1], [0]] [1, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_40 : claim [false, false, true, false, true, false, false, false] 4 [0, 3] [2] [[1], [0]] [2, 0] := by
  exact certify [false, false, true, false, true, false, false, false] 4 [0, 3] [2] [[1], [0]] [2, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_41 : claim [false, false, true, false, true, false, false, true] 2 [3] [] [[]] [0] := by
  exact certify [false, false, true, false, true, false, false, true] 2 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_42 : claim [false, false, true, false, true, false, true, false] 0 [] [] [] [] := by
  exact certify [false, false, true, false, true, false, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_43 : claim [false, false, true, false, true, false, true, true] 3 [3] [] [[]] [0] := by
  exact certify [false, false, true, false, true, false, true, true] 3 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_44 : claim [false, false, true, false, true, true, false, false] 2 [0] [] [[]] [2] := by
  exact certify [false, false, true, false, true, true, false, false] 2 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_45 : claim [false, false, true, false, true, true, false, true] 4 [0, 3, 6] [2, 3] [[1, 1], [0, 1], [1, 0]] [2, 0, 3] := by
  exact certify [false, false, true, false, true, true, false, true] 4 [0, 3, 6] [2, 3] [[1, 1], [0, 1], [1, 0]] [2, 0, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_46 : claim [false, false, true, false, true, true, true, false] 4 [0, 2] [1] [[0], [1]] [2, 1] := by
  exact certify [false, false, true, false, true, true, true, false] 4 [0, 2] [1] [[0], [1]] [2, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_47 : claim [false, false, true, false, true, true, true, true] 0 [] [] [] [] := by
  exact certify [false, false, true, false, true, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_48 : claim [false, false, true, true, false, false, false, false] 3 [0] [] [[]] [2] := by
  exact certify [false, false, true, true, false, false, false, false] 3 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_49 : claim [false, false, true, true, false, false, false, true] 0 [] [] [] [] := by
  exact certify [false, false, true, true, false, false, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_50 : claim [false, false, true, true, false, false, true, false] 0 [] [] [] [] := by
  exact certify [false, false, true, true, false, false, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_51 : claim [false, false, true, true, false, false, true, true] 0 [] [] [] [] := by
  exact certify [false, false, true, true, false, false, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_52 : claim [false, false, true, true, false, true, false, false] 2 [0] [] [[]] [2] := by
  exact certify [false, false, true, true, false, true, false, false] 2 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_53 : claim [false, false, true, true, false, true, false, true] 4 [0, 6] [3] [[1], [0]] [2, 3] := by
  exact certify [false, false, true, true, false, true, false, true] 4 [0, 6] [3] [[1], [0]] [2, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_54 : claim [false, false, true, true, false, true, true, false] 4 [0, 2, 4] [1, 4] [[0, 1], [1, 0], [1, 1]] [2, 1, 0] := by
  exact certify [false, false, true, true, false, true, true, false] 4 [0, 2, 4] [1, 4] [[0, 1], [1, 0], [1, 1]] [2, 1, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_55 : claim [false, false, true, true, false, true, true, true] 0 [] [] [] [] := by
  exact certify [false, false, true, true, false, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_56 : claim [false, false, true, true, true, false, false, false] 2 [0] [] [[]] [2] := by
  exact certify [false, false, true, true, true, false, false, false] 2 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_57 : claim [false, false, true, true, true, false, false, true] 4 [0, 3, 5] [2, 4] [[1, 1], [0, 0], [0, 1]] [2, 0, 1] := by
  exact certify [false, false, true, true, true, false, false, true] 4 [0, 3, 5] [2, 4] [[1, 1], [0, 0], [0, 1]] [2, 0, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_58 : claim [false, false, true, true, true, false, true, false] 4 [0, 1] [1] [[0], [1]] [2, 3] := by
  exact certify [false, false, true, true, true, false, true, false] 4 [0, 1] [1] [[0], [1]] [2, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_59 : claim [false, false, true, true, true, false, true, true] 0 [] [] [] [] := by
  exact certify [false, false, true, true, true, false, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_60 : claim [false, false, true, true, true, true, false, false] 1 [0] [] [[]] [2] := by
  exact certify [false, false, true, true, true, true, false, false] 1 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_61 : claim [false, false, true, true, true, true, false, true] 2 [0] [] [[]] [2] := by
  exact certify [false, false, true, true, true, true, false, true] 2 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_62 : claim [false, false, true, true, true, true, true, false] 2 [0] [] [[]] [2] := by
  exact certify [false, false, true, true, true, true, true, false] 2 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_63 : claim [false, false, true, true, true, true, true, true] 3 [0] [] [[]] [2] := by
  exact certify [false, false, true, true, true, true, true, true] 3 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_64 : claim [false, true, false, false, false, false, false, false] 0 [] [] [] [] := by
  exact certify [false, true, false, false, false, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_65 : claim [false, true, false, false, false, false, false, true] 4 [3, 7] [1] [[0], [1]] [0, 2] := by
  exact certify [false, true, false, false, false, false, false, true] 4 [3, 7] [1] [[0], [1]] [0, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_66 : claim [false, true, false, false, false, false, true, false] 4 [1, 2, 7] [2, 3] [[0, 1], [1, 0], [0, 0]] [3, 1, 2] := by
  exact certify [false, true, false, false, false, false, true, false] 4 [1, 2, 7] [2, 3] [[0, 1], [1, 0], [0, 0]] [3, 1, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_67 : claim [false, true, false, false, false, false, true, true] 2 [7] [] [[]] [2] := by
  exact certify [false, true, false, false, false, false, true, true] 2 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_68 : claim [false, true, false, false, false, true, false, false] 3 [2] [] [[]] [1] := by
  exact certify [false, true, false, false, false, true, false, false] 3 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_69 : claim [false, true, false, false, false, true, false, true] 0 [] [] [] [] := by
  exact certify [false, true, false, false, false, true, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_70 : claim [false, true, false, false, false, true, true, false] 2 [2] [] [[]] [1] := by
  exact certify [false, true, false, false, false, true, true, false] 2 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_71 : claim [false, true, false, false, false, true, true, true] 4 [2, 7] [2] [[1], [0]] [1, 2] := by
  exact certify [false, true, false, false, false, true, true, true] 4 [2, 7] [2] [[1], [0]] [1, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_72 : claim [false, true, false, false, true, false, false, false] 4 [1, 3] [1] [[1], [0]] [3, 0] := by
  exact certify [false, true, false, false, true, false, false, false] 4 [1, 3] [1] [[1], [0]] [3, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_73 : claim [false, true, false, false, true, false, false, true] 2 [3] [] [[]] [0] := by
  exact certify [false, true, false, false, true, false, false, true] 2 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_74 : claim [false, true, false, false, true, false, true, false] 2 [1] [] [[]] [3] := by
  exact certify [false, true, false, false, true, false, true, false] 2 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_75 : claim [false, true, false, false, true, false, true, true] 4 [1, 3, 7] [1, 3] [[1, 1], [0, 1], [1, 0]] [3, 0, 2] := by
  exact certify [false, true, false, false, true, false, true, true] 4 [1, 3, 7] [1, 3] [[1, 1], [0, 1], [1, 0]] [3, 0, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_76 : claim [false, true, false, false, true, true, false, false] 0 [] [] [] [] := by
  exact certify [false, true, false, false, true, true, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_77 : claim [false, true, false, false, true, true, false, true] 3 [3] [] [[]] [0] := by
  exact certify [false, true, false, false, true, true, false, true] 3 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_78 : claim [false, true, false, false, true, true, true, false] 4 [1, 2] [2] [[0], [1]] [3, 1] := by
  exact certify [false, true, false, false, true, true, true, false] 4 [1, 2] [2] [[0], [1]] [3, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_79 : claim [false, true, false, false, true, true, true, true] 0 [] [] [] [] := by
  exact certify [false, true, false, false, true, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_80 : claim [false, true, false, true, false, false, false, false] 3 [1] [] [[]] [3] := by
  exact certify [false, true, false, true, false, false, false, false] 3 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_81 : claim [false, true, false, true, false, false, false, true] 0 [] [] [] [] := by
  exact certify [false, true, false, true, false, false, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_82 : claim [false, true, false, true, false, false, true, false] 2 [1] [] [[]] [3] := by
  exact certify [false, true, false, true, false, false, true, false] 2 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_83 : claim [false, true, false, true, false, false, true, true] 4 [1, 7] [3] [[1], [0]] [3, 2] := by
  exact certify [false, true, false, true, false, false, true, true] 4 [1, 7] [3] [[1], [0]] [3, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_84 : claim [false, true, false, true, false, true, false, false] 0 [] [] [] [] := by
  exact certify [false, true, false, true, false, true, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_85 : claim [false, true, false, true, false, true, false, true] 0 [] [] [] [] := by
  exact certify [false, true, false, true, false, true, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_86 : claim [false, true, false, true, false, true, true, false] 4 [1, 2, 4] [2, 4] [[0, 1], [1, 0], [1, 1]] [3, 1, 0] := by
  exact certify [false, true, false, true, false, true, true, false] 4 [1, 2, 4] [2, 4] [[0, 1], [1, 0], [1, 1]] [3, 1, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_87 : claim [false, true, false, true, false, true, true, true] 0 [] [] [] [] := by
  exact certify [false, true, false, true, false, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_88 : claim [false, true, false, true, true, false, false, false] 2 [1] [] [[]] [3] := by
  exact certify [false, true, false, true, true, false, false, false] 2 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_89 : claim [false, true, false, true, true, false, false, true] 4 [1, 3, 5] [1, 4] [[1, 1], [0, 0], [0, 1]] [3, 0, 1] := by
  exact certify [false, true, false, true, true, false, false, true] 4 [1, 3, 5] [1, 4] [[1, 1], [0, 0], [0, 1]] [3, 0, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_90 : claim [false, true, false, true, true, false, true, false] 1 [1] [] [[]] [3] := by
  exact certify [false, true, false, true, true, false, true, false] 1 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_91 : claim [false, true, false, true, true, false, true, true] 2 [1] [] [[]] [3] := by
  exact certify [false, true, false, true, true, false, true, true] 2 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_92 : claim [false, true, false, true, true, true, false, false] 4 [0, 1] [1] [[0], [1]] [2, 3] := by
  exact certify [false, true, false, true, true, true, false, false] 4 [0, 1] [1] [[0], [1]] [2, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_93 : claim [false, true, false, true, true, true, false, true] 0 [] [] [] [] := by
  exact certify [false, true, false, true, true, true, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_94 : claim [false, true, false, true, true, true, true, false] 2 [1] [] [[]] [3] := by
  exact certify [false, true, false, true, true, true, true, false] 2 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_95 : claim [false, true, false, true, true, true, true, true] 3 [1] [] [[]] [3] := by
  exact certify [false, true, false, true, true, true, true, true] 3 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_96 : claim [false, true, true, false, false, false, false, false] 4 [2, 3] [1] [[1], [0]] [1, 0] := by
  exact certify [false, true, true, false, false, false, false, false] 4 [2, 3] [1] [[1], [0]] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_97 : claim [false, true, true, false, false, false, false, true] 2 [3] [] [[]] [0] := by
  exact certify [false, true, true, false, false, false, false, true] 2 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_98 : claim [false, true, true, false, false, false, true, false] 2 [2] [] [[]] [1] := by
  exact certify [false, true, true, false, false, false, true, false] 2 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_99 : claim [false, true, true, false, false, false, true, true] 4 [2, 3, 7] [1, 2] [[1, 1], [0, 0], [1, 0]] [1, 0, 2] := by
  exact certify [false, true, true, false, false, false, true, true] 4 [2, 3, 7] [1, 2] [[1, 1], [0, 0], [1, 0]] [1, 0, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_100 : claim [false, true, true, false, false, true, false, false] 2 [2] [] [[]] [1] := by
  exact certify [false, true, true, false, false, true, false, false] 2 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_101 : claim [false, true, true, false, false, true, false, true] 4 [2, 3, 6] [1, 2] [[1, 1], [0, 0], [0, 1]] [1, 0, 3] := by
  exact certify [false, true, true, false, false, true, false, true] 4 [2, 3, 6] [1, 2] [[1, 1], [0, 0], [0, 1]] [1, 0, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_102 : claim [false, true, true, false, false, true, true, false] 1 [2] [] [[]] [1] := by
  exact certify [false, true, true, false, false, true, true, false] 1 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_103 : claim [false, true, true, false, false, true, true, true] 2 [2] [] [[]] [1] := by
  exact certify [false, true, true, false, false, true, true, true] 2 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_104 : claim [false, true, true, false, true, false, false, false] 2 [3] [] [[]] [0] := by
  exact certify [false, true, true, false, true, false, false, false] 2 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_105 : claim [false, true, true, false, true, false, false, true] 1 [3] [] [[]] [0] := by
  exact certify [false, true, true, false, true, false, false, true] 1 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_106 : claim [false, true, true, false, true, false, true, false] 4 [1, 2, 3] [1, 2] [[1, 0], [1, 1], [0, 0]] [3, 1, 0] := by
  exact certify [false, true, true, false, true, false, true, false] 4 [1, 2, 3] [1, 2] [[1, 0], [1, 1], [0, 0]] [3, 1, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_107 : claim [false, true, true, false, true, false, true, true] 2 [3] [] [[]] [0] := by
  exact certify [false, true, true, false, true, false, true, true] 2 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_108 : claim [false, true, true, false, true, true, false, false] 4 [0, 2, 3] [1, 2] [[0, 1], [1, 1], [0, 0]] [2, 1, 0] := by
  exact certify [false, true, true, false, true, true, false, false] 4 [0, 2, 3] [1, 2] [[0, 1], [1, 1], [0, 0]] [2, 1, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_109 : claim [false, true, true, false, true, true, false, true] 2 [3] [] [[]] [0] := by
  exact certify [false, true, true, false, true, true, false, true] 2 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_110 : claim [false, true, true, false, true, true, true, false] 2 [2] [] [[]] [1] := by
  exact certify [false, true, true, false, true, true, true, false] 2 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_111 : claim [false, true, true, false, true, true, true, true] 4 [2, 3] [1] [[1], [0]] [1, 0] := by
  exact certify [false, true, true, false, true, true, true, true] 4 [2, 3] [1] [[1], [0]] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_112 : claim [false, true, true, true, false, false, false, false] 0 [] [] [] [] := by
  exact certify [false, true, true, true, false, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_113 : claim [false, true, true, true, false, false, false, true] 3 [3] [] [[]] [0] := by
  exact certify [false, true, true, true, false, false, false, true] 3 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_114 : claim [false, true, true, true, false, false, true, false] 4 [1, 2] [2] [[0], [1]] [3, 1] := by
  exact certify [false, true, true, true, false, false, true, false] 4 [1, 2] [2] [[0], [1]] [3, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_115 : claim [false, true, true, true, false, false, true, true] 0 [] [] [] [] := by
  exact certify [false, true, true, true, false, false, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_116 : claim [false, true, true, true, false, true, false, false] 4 [0, 2] [1] [[0], [1]] [2, 1] := by
  exact certify [false, true, true, true, false, true, false, false] 4 [0, 2] [1] [[0], [1]] [2, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_117 : claim [false, true, true, true, false, true, false, true] 0 [] [] [] [] := by
  exact certify [false, true, true, true, false, true, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_118 : claim [false, true, true, true, false, true, true, false] 2 [2] [] [[]] [1] := by
  exact certify [false, true, true, true, false, true, true, false] 2 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_119 : claim [false, true, true, true, false, true, true, true] 3 [2] [] [[]] [1] := by
  exact certify [false, true, true, true, false, true, true, true] 3 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_120 : claim [false, true, true, true, true, false, false, false] 4 [0, 1, 3] [1, 2] [[0, 1], [1, 0], [0, 0]] [2, 3, 0] := by
  exact certify [false, true, true, true, true, false, false, false] 4 [0, 1, 3] [1, 2] [[0, 1], [1, 0], [0, 0]] [2, 3, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_121 : claim [false, true, true, true, true, false, false, true] 2 [3] [] [[]] [0] := by
  exact certify [false, true, true, true, true, false, false, true] 2 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_122 : claim [false, true, true, true, true, false, true, false] 2 [1] [] [[]] [3] := by
  exact certify [false, true, true, true, true, false, true, false] 2 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_123 : claim [false, true, true, true, true, false, true, true] 4 [1, 3] [1] [[1], [0]] [3, 0] := by
  exact certify [false, true, true, true, true, false, true, true] 4 [1, 3] [1] [[1], [0]] [3, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_124 : claim [false, true, true, true, true, true, false, false] 2 [0] [] [[]] [2] := by
  exact certify [false, true, true, true, true, true, false, false] 2 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_125 : claim [false, true, true, true, true, true, false, true] 4 [0, 3] [2] [[1], [0]] [2, 0] := by
  exact certify [false, true, true, true, true, true, false, true] 4 [0, 3] [2] [[1], [0]] [2, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_126 : claim [false, true, true, true, true, true, true, false] 4 [0, 1, 2] [1, 2] [[0, 1], [1, 0], [1, 1]] [2, 3, 1] := by
  exact certify [false, true, true, true, true, true, true, false] 4 [0, 1, 2] [1, 2] [[0, 1], [1, 0], [1, 1]] [2, 3, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_127 : claim [false, true, true, true, true, true, true, true] 0 [] [] [] [] := by
  exact certify [false, true, true, true, true, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_128 : claim [true, false, false, false, false, false, false, false] 0 [] [] [] [] := by
  exact certify [true, false, false, false, false, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_129 : claim [true, false, false, false, false, false, false, true] 4 [5, 6, 7] [1, 2] [[0, 0], [0, 1], [1, 0]] [1, 3, 2] := by
  exact certify [true, false, false, false, false, false, false, true] 4 [5, 6, 7] [1, 2] [[0, 0], [0, 1], [1, 0]] [1, 3, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_130 : claim [true, false, false, false, false, false, true, false] 4 [4, 7] [2] [[1], [0]] [0, 2] := by
  exact certify [true, false, false, false, false, false, true, false] 4 [4, 7] [2] [[1], [0]] [0, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_131 : claim [true, false, false, false, false, false, true, true] 2 [7] [] [[]] [2] := by
  exact certify [true, false, false, false, false, false, true, true] 2 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_132 : claim [true, false, false, false, false, true, false, false] 4 [4, 6] [1] [[1], [0]] [0, 3] := by
  exact certify [true, false, false, false, false, true, false, false] 4 [4, 6] [1] [[1], [0]] [0, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_133 : claim [true, false, false, false, false, true, false, true] 2 [6] [] [[]] [3] := by
  exact certify [true, false, false, false, false, true, false, true] 2 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_134 : claim [true, false, false, false, false, true, true, false] 2 [4] [] [[]] [0] := by
  exact certify [true, false, false, false, false, true, true, false] 2 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_135 : claim [true, false, false, false, false, true, true, true] 4 [4, 6, 7] [1, 2] [[1, 1], [0, 1], [1, 0]] [0, 3, 2] := by
  exact certify [true, false, false, false, false, true, true, true] 4 [4, 6, 7] [1, 2] [[1, 1], [0, 1], [1, 0]] [0, 3, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_136 : claim [true, false, false, false, true, false, false, false] 3 [5] [] [[]] [1] := by
  exact certify [true, false, false, false, true, false, false, false] 3 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_137 : claim [true, false, false, false, true, false, false, true] 2 [5] [] [[]] [1] := by
  exact certify [true, false, false, false, true, false, false, true] 2 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_138 : claim [true, false, false, false, true, false, true, false] 0 [] [] [] [] := by
  exact certify [true, false, false, false, true, false, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_139 : claim [true, false, false, false, true, false, true, true] 4 [5, 7] [1] [[0], [1]] [1, 2] := by
  exact certify [true, false, false, false, true, false, true, true] 4 [5, 7] [1] [[0], [1]] [1, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_140 : claim [true, false, false, false, true, true, false, false] 0 [] [] [] [] := by
  exact certify [true, false, false, false, true, true, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_141 : claim [true, false, false, false, true, true, false, true] 4 [5, 6] [2] [[0], [1]] [1, 3] := by
  exact certify [true, false, false, false, true, true, false, true] 4 [5, 6] [2] [[0], [1]] [1, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_142 : claim [true, false, false, false, true, true, true, false] 3 [4] [] [[]] [0] := by
  exact certify [true, false, false, false, true, true, true, false] 3 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_143 : claim [true, false, false, false, true, true, true, true] 0 [] [] [] [] := by
  exact certify [true, false, false, false, true, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_144 : claim [true, false, false, true, false, false, false, false] 4 [4, 5] [1] [[1], [0]] [0, 1] := by
  exact certify [true, false, false, true, false, false, false, false] 4 [4, 5] [1] [[1], [0]] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_145 : claim [true, false, false, true, false, false, false, true] 2 [5] [] [[]] [1] := by
  exact certify [true, false, false, true, false, false, false, true] 2 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_146 : claim [true, false, false, true, false, false, true, false] 2 [4] [] [[]] [0] := by
  exact certify [true, false, false, true, false, false, true, false] 2 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_147 : claim [true, false, false, true, false, false, true, true] 4 [4, 5, 7] [1, 2] [[1, 1], [0, 0], [1, 0]] [0, 1, 2] := by
  exact certify [true, false, false, true, false, false, true, true] 4 [4, 5, 7] [1, 2] [[1, 1], [0, 0], [1, 0]] [0, 1, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_148 : claim [true, false, false, true, false, true, false, false] 2 [4] [] [[]] [0] := by
  exact certify [true, false, false, true, false, true, false, false] 2 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_149 : claim [true, false, false, true, false, true, false, true] 4 [4, 5, 6] [1, 2] [[1, 1], [0, 0], [0, 1]] [0, 1, 3] := by
  exact certify [true, false, false, true, false, true, false, true] 4 [4, 5, 6] [1, 2] [[1, 1], [0, 0], [0, 1]] [0, 1, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_150 : claim [true, false, false, true, false, true, true, false] 1 [4] [] [[]] [0] := by
  exact certify [true, false, false, true, false, true, true, false] 1 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_151 : claim [true, false, false, true, false, true, true, true] 2 [4] [] [[]] [0] := by
  exact certify [true, false, false, true, false, true, true, true] 2 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_152 : claim [true, false, false, true, true, false, false, false] 2 [5] [] [[]] [1] := by
  exact certify [true, false, false, true, true, false, false, false] 2 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_153 : claim [true, false, false, true, true, false, false, true] 1 [5] [] [[]] [1] := by
  exact certify [true, false, false, true, true, false, false, true] 1 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_154 : claim [true, false, false, true, true, false, true, false] 4 [1, 4, 5] [1, 2] [[1, 0], [1, 1], [0, 0]] [3, 0, 1] := by
  exact certify [true, false, false, true, true, false, true, false] 4 [1, 4, 5] [1, 2] [[1, 0], [1, 1], [0, 0]] [3, 0, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_155 : claim [true, false, false, true, true, false, true, true] 2 [5] [] [[]] [1] := by
  exact certify [true, false, false, true, true, false, true, true] 2 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_156 : claim [true, false, false, true, true, true, false, false] 4 [0, 4, 5] [1, 2] [[0, 1], [1, 1], [0, 0]] [2, 0, 1] := by
  exact certify [true, false, false, true, true, true, false, false] 4 [0, 4, 5] [1, 2] [[0, 1], [1, 1], [0, 0]] [2, 0, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_157 : claim [true, false, false, true, true, true, false, true] 2 [5] [] [[]] [1] := by
  exact certify [true, false, false, true, true, true, false, true] 2 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_158 : claim [true, false, false, true, true, true, true, false] 2 [4] [] [[]] [0] := by
  exact certify [true, false, false, true, true, true, true, false] 2 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_159 : claim [true, false, false, true, true, true, true, true] 4 [4, 5] [1] [[1], [0]] [0, 1] := by
  exact certify [true, false, false, true, true, true, true, true] 4 [4, 5] [1] [[1], [0]] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_160 : claim [true, false, true, false, false, false, false, false] 3 [6] [] [[]] [3] := by
  exact certify [true, false, true, false, false, false, false, false] 3 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_161 : claim [true, false, true, false, false, false, false, true] 2 [6] [] [[]] [3] := by
  exact certify [true, false, true, false, false, false, false, true] 2 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_162 : claim [true, false, true, false, false, false, true, false] 0 [] [] [] [] := by
  exact certify [true, false, true, false, false, false, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_163 : claim [true, false, true, false, false, false, true, true] 4 [6, 7] [1] [[0], [1]] [3, 2] := by
  exact certify [true, false, true, false, false, false, true, true] 4 [6, 7] [1] [[0], [1]] [3, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_164 : claim [true, false, true, false, false, true, false, false] 2 [6] [] [[]] [3] := by
  exact certify [true, false, true, false, false, true, false, false] 2 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_165 : claim [true, false, true, false, false, true, false, true] 1 [6] [] [[]] [3] := by
  exact certify [true, false, true, false, false, true, false, true] 1 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_166 : claim [true, false, true, false, false, true, true, false] 4 [2, 4, 6] [1, 4] [[1, 0], [1, 1], [0, 0]] [1, 0, 3] := by
  exact certify [true, false, true, false, false, true, true, false] 4 [2, 4, 6] [1, 4] [[1, 0], [1, 1], [0, 0]] [1, 0, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_167 : claim [true, false, true, false, false, true, true, true] 2 [6] [] [[]] [3] := by
  exact certify [true, false, true, false, false, true, true, true] 2 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_168 : claim [true, false, true, false, true, false, false, false] 0 [] [] [] [] := by
  exact certify [true, false, true, false, true, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_169 : claim [true, false, true, false, true, false, false, true] 4 [3, 5, 6] [2, 4] [[0, 0], [0, 1], [1, 0]] [0, 1, 3] := by
  exact certify [true, false, true, false, true, false, false, true] 4 [3, 5, 6] [2, 4] [[0, 0], [0, 1], [1, 0]] [0, 1, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_170 : claim [true, false, true, false, true, false, true, false] 0 [] [] [] [] := by
  exact certify [true, false, true, false, true, false, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_171 : claim [true, false, true, false, true, false, true, true] 0 [] [] [] [] := by
  exact certify [true, false, true, false, true, false, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_172 : claim [true, false, true, false, true, true, false, false] 4 [0, 6] [3] [[1], [0]] [2, 3] := by
  exact certify [true, false, true, false, true, true, false, false] 4 [0, 6] [3] [[1], [0]] [2, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_173 : claim [true, false, true, false, true, true, false, true] 2 [6] [] [[]] [3] := by
  exact certify [true, false, true, false, true, true, false, true] 2 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_174 : claim [true, false, true, false, true, true, true, false] 0 [] [] [] [] := by
  exact certify [true, false, true, false, true, true, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_175 : claim [true, false, true, false, true, true, true, true] 3 [6] [] [[]] [3] := by
  exact certify [true, false, true, false, true, true, true, true] 3 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_176 : claim [true, false, true, true, false, false, false, false] 0 [] [] [] [] := by
  exact certify [true, false, true, true, false, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_177 : claim [true, false, true, true, false, false, false, true] 4 [5, 6] [2] [[0], [1]] [1, 3] := by
  exact certify [true, false, true, true, false, false, false, true] 4 [5, 6] [2] [[0], [1]] [1, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_178 : claim [true, false, true, true, false, false, true, false] 3 [4] [] [[]] [0] := by
  exact certify [true, false, true, true, false, false, true, false] 3 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_179 : claim [true, false, true, true, false, false, true, true] 0 [] [] [] [] := by
  exact certify [true, false, true, true, false, false, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_180 : claim [true, false, true, true, false, true, false, false] 4 [0, 4, 6] [1, 3] [[0, 1], [1, 0], [0, 0]] [2, 0, 3] := by
  exact certify [true, false, true, true, false, true, false, false] 4 [0, 4, 6] [1, 3] [[0, 1], [1, 0], [0, 0]] [2, 0, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_181 : claim [true, false, true, true, false, true, false, true] 2 [6] [] [[]] [3] := by
  exact certify [true, false, true, true, false, true, false, true] 2 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_182 : claim [true, false, true, true, false, true, true, false] 2 [4] [] [[]] [0] := by
  exact certify [true, false, true, true, false, true, true, false] 2 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_183 : claim [true, false, true, true, false, true, true, true] 4 [4, 6] [1] [[1], [0]] [0, 3] := by
  exact certify [true, false, true, true, false, true, true, true] 4 [4, 6] [1] [[1], [0]] [0, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_184 : claim [true, false, true, true, true, false, false, false] 4 [0, 5] [2] [[1], [0]] [2, 1] := by
  exact certify [true, false, true, true, true, false, false, false] 4 [0, 5] [2] [[1], [0]] [2, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_185 : claim [true, false, true, true, true, false, false, true] 2 [5] [] [[]] [1] := by
  exact certify [true, false, true, true, true, false, false, true] 2 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_186 : claim [true, false, true, true, true, false, true, false] 0 [] [] [] [] := by
  exact certify [true, false, true, true, true, false, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_187 : claim [true, false, true, true, true, false, true, true] 3 [5] [] [[]] [1] := by
  exact certify [true, false, true, true, true, false, true, true] 3 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_188 : claim [true, false, true, true, true, true, false, false] 2 [0] [] [[]] [2] := by
  exact certify [true, false, true, true, true, true, false, false] 2 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_189 : claim [true, false, true, true, true, true, false, true] 4 [0, 5, 6] [2, 3] [[1, 1], [0, 1], [1, 0]] [2, 1, 3] := by
  exact certify [true, false, true, true, true, true, false, true] 4 [0, 5, 6] [2, 3] [[1, 1], [0, 1], [1, 0]] [2, 1, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_190 : claim [true, false, true, true, true, true, true, false] 4 [0, 4] [1] [[0], [1]] [2, 0] := by
  exact certify [true, false, true, true, true, true, true, false] 4 [0, 4] [1] [[0], [1]] [2, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_191 : claim [true, false, true, true, true, true, true, true] 0 [] [] [] [] := by
  exact certify [true, false, true, true, true, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_192 : claim [true, true, false, false, false, false, false, false] 3 [7] [] [[]] [2] := by
  exact certify [true, true, false, false, false, false, false, false] 3 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_193 : claim [true, true, false, false, false, false, false, true] 2 [7] [] [[]] [2] := by
  exact certify [true, true, false, false, false, false, false, true] 2 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_194 : claim [true, true, false, false, false, false, true, false] 2 [7] [] [[]] [2] := by
  exact certify [true, true, false, false, false, false, true, false] 2 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_195 : claim [true, true, false, false, false, false, true, true] 1 [7] [] [[]] [2] := by
  exact certify [true, true, false, false, false, false, true, true] 1 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_196 : claim [true, true, false, false, false, true, false, false] 0 [] [] [] [] := by
  exact certify [true, true, false, false, false, true, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_197 : claim [true, true, false, false, false, true, false, true] 4 [6, 7] [1] [[0], [1]] [3, 2] := by
  exact certify [true, true, false, false, false, true, false, true] 4 [6, 7] [1] [[0], [1]] [3, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_198 : claim [true, true, false, false, false, true, true, false] 4 [2, 4, 7] [2, 4] [[1, 0], [1, 1], [0, 0]] [1, 0, 2] := by
  exact certify [true, true, false, false, false, true, true, false] 4 [2, 4, 7] [2, 4] [[1, 0], [1, 1], [0, 0]] [1, 0, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_199 : claim [true, true, false, false, false, true, true, true] 2 [7] [] [[]] [2] := by
  exact certify [true, true, false, false, false, true, true, true] 2 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_200 : claim [true, true, false, false, true, false, false, false] 0 [] [] [] [] := by
  exact certify [true, true, false, false, true, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_201 : claim [true, true, false, false, true, false, false, true] 4 [3, 5, 7] [1, 4] [[0, 0], [0, 1], [1, 0]] [0, 1, 2] := by
  exact certify [true, true, false, false, true, false, false, true] 4 [3, 5, 7] [1, 4] [[0, 0], [0, 1], [1, 0]] [0, 1, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_202 : claim [true, true, false, false, true, false, true, false] 4 [1, 7] [3] [[1], [0]] [3, 2] := by
  exact certify [true, true, false, false, true, false, true, false] 4 [1, 7] [3] [[1], [0]] [3, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_203 : claim [true, true, false, false, true, false, true, true] 2 [7] [] [[]] [2] := by
  exact certify [true, true, false, false, true, false, true, true] 2 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_204 : claim [true, true, false, false, true, true, false, false] 0 [] [] [] [] := by
  exact certify [true, true, false, false, true, true, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_205 : claim [true, true, false, false, true, true, false, true] 0 [] [] [] [] := by
  exact certify [true, true, false, false, true, true, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_206 : claim [true, true, false, false, true, true, true, false] 0 [] [] [] [] := by
  exact certify [true, true, false, false, true, true, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_207 : claim [true, true, false, false, true, true, true, true] 3 [7] [] [[]] [2] := by
  exact certify [true, true, false, false, true, true, true, true] 3 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_208 : claim [true, true, false, true, false, false, false, false] 0 [] [] [] [] := by
  exact certify [true, true, false, true, false, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_209 : claim [true, true, false, true, false, false, false, true] 4 [5, 7] [1] [[0], [1]] [1, 2] := by
  exact certify [true, true, false, true, false, false, false, true] 4 [5, 7] [1] [[0], [1]] [1, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_210 : claim [true, true, false, true, false, false, true, false] 4 [1, 4, 7] [2, 3] [[0, 1], [1, 0], [0, 0]] [3, 0, 2] := by
  exact certify [true, true, false, true, false, false, true, false] 4 [1, 4, 7] [2, 3] [[0, 1], [1, 0], [0, 0]] [3, 0, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_211 : claim [true, true, false, true, false, false, true, true] 2 [7] [] [[]] [2] := by
  exact certify [true, true, false, true, false, false, true, true] 2 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_212 : claim [true, true, false, true, false, true, false, false] 3 [4] [] [[]] [0] := by
  exact certify [true, true, false, true, false, true, false, false] 3 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_213 : claim [true, true, false, true, false, true, false, true] 0 [] [] [] [] := by
  exact certify [true, true, false, true, false, true, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_214 : claim [true, true, false, true, false, true, true, false] 2 [4] [] [[]] [0] := by
  exact certify [true, true, false, true, false, true, true, false] 2 [4] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_215 : claim [true, true, false, true, false, true, true, true] 4 [4, 7] [2] [[1], [0]] [0, 2] := by
  exact certify [true, true, false, true, false, true, true, true] 4 [4, 7] [2] [[1], [0]] [0, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_216 : claim [true, true, false, true, true, false, false, false] 4 [1, 5] [1] [[1], [0]] [3, 1] := by
  exact certify [true, true, false, true, true, false, false, false] 4 [1, 5] [1] [[1], [0]] [3, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_217 : claim [true, true, false, true, true, false, false, true] 2 [5] [] [[]] [1] := by
  exact certify [true, true, false, true, true, false, false, true] 2 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_218 : claim [true, true, false, true, true, false, true, false] 2 [1] [] [[]] [3] := by
  exact certify [true, true, false, true, true, false, true, false] 2 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_219 : claim [true, true, false, true, true, false, true, true] 4 [1, 5, 7] [1, 3] [[1, 1], [0, 1], [1, 0]] [3, 1, 2] := by
  exact certify [true, true, false, true, true, false, true, true] 4 [1, 5, 7] [1, 3] [[1, 1], [0, 1], [1, 0]] [3, 1, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_220 : claim [true, true, false, true, true, true, false, false] 0 [] [] [] [] := by
  exact certify [true, true, false, true, true, true, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_221 : claim [true, true, false, true, true, true, false, true] 3 [5] [] [[]] [1] := by
  exact certify [true, true, false, true, true, true, false, true] 3 [5] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_222 : claim [true, true, false, true, true, true, true, false] 4 [1, 4] [2] [[0], [1]] [3, 0] := by
  exact certify [true, true, false, true, true, true, true, false] 4 [1, 4] [2] [[0], [1]] [3, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_223 : claim [true, true, false, true, true, true, true, true] 0 [] [] [] [] := by
  exact certify [true, true, false, true, true, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_224 : claim [true, true, true, false, false, false, false, false] 0 [] [] [] [] := by
  exact certify [true, true, true, false, false, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_225 : claim [true, true, true, false, false, false, false, true] 4 [3, 6, 7] [1, 2] [[0, 0], [0, 1], [1, 0]] [0, 3, 2] := by
  exact certify [true, true, true, false, false, false, false, true] 4 [3, 6, 7] [1, 2] [[0, 0], [0, 1], [1, 0]] [0, 3, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_226 : claim [true, true, true, false, false, false, true, false] 4 [2, 7] [2] [[1], [0]] [1, 2] := by
  exact certify [true, true, true, false, false, false, true, false] 4 [2, 7] [2] [[1], [0]] [1, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_227 : claim [true, true, true, false, false, false, true, true] 2 [7] [] [[]] [2] := by
  exact certify [true, true, true, false, false, false, true, true] 2 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_228 : claim [true, true, true, false, false, true, false, false] 4 [2, 6] [1] [[1], [0]] [1, 3] := by
  exact certify [true, true, true, false, false, true, false, false] 4 [2, 6] [1] [[1], [0]] [1, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_229 : claim [true, true, true, false, false, true, false, true] 2 [6] [] [[]] [3] := by
  exact certify [true, true, true, false, false, true, false, true] 2 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_230 : claim [true, true, true, false, false, true, true, false] 2 [2] [] [[]] [1] := by
  exact certify [true, true, true, false, false, true, true, false] 2 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_231 : claim [true, true, true, false, false, true, true, true] 4 [2, 6, 7] [1, 2] [[1, 1], [0, 1], [1, 0]] [1, 3, 2] := by
  exact certify [true, true, true, false, false, true, true, true] 4 [2, 6, 7] [1, 2] [[1, 1], [0, 1], [1, 0]] [1, 3, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_232 : claim [true, true, true, false, true, false, false, false] 3 [3] [] [[]] [0] := by
  exact certify [true, true, true, false, true, false, false, false] 3 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_233 : claim [true, true, true, false, true, false, false, true] 2 [3] [] [[]] [0] := by
  exact certify [true, true, true, false, true, false, false, true] 2 [3] [] [[]] [0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_234 : claim [true, true, true, false, true, false, true, false] 0 [] [] [] [] := by
  exact certify [true, true, true, false, true, false, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_235 : claim [true, true, true, false, true, false, true, true] 4 [3, 7] [1] [[0], [1]] [0, 2] := by
  exact certify [true, true, true, false, true, false, true, true] 4 [3, 7] [1] [[0], [1]] [0, 2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_236 : claim [true, true, true, false, true, true, false, false] 0 [] [] [] [] := by
  exact certify [true, true, true, false, true, true, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_237 : claim [true, true, true, false, true, true, false, true] 4 [3, 6] [2] [[0], [1]] [0, 3] := by
  exact certify [true, true, true, false, true, true, false, true] 4 [3, 6] [2] [[0], [1]] [0, 3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_238 : claim [true, true, true, false, true, true, true, false] 3 [2] [] [[]] [1] := by
  exact certify [true, true, true, false, true, true, true, false] 3 [2] [] [[]] [1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_239 : claim [true, true, true, false, true, true, true, true] 0 [] [] [] [] := by
  exact certify [true, true, true, false, true, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_240 : claim [true, true, true, true, false, false, false, false] 0 [] [] [] [] := by
  exact certify [true, true, true, true, false, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_241 : claim [true, true, true, true, false, false, false, true] 0 [] [] [] [] := by
  exact certify [true, true, true, true, false, false, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_242 : claim [true, true, true, true, false, false, true, false] 0 [] [] [] [] := by
  exact certify [true, true, true, true, false, false, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_243 : claim [true, true, true, true, false, false, true, true] 3 [7] [] [[]] [2] := by
  exact certify [true, true, true, true, false, false, true, true] 3 [7] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_244 : claim [true, true, true, true, false, true, false, false] 0 [] [] [] [] := by
  exact certify [true, true, true, true, false, true, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_245 : claim [true, true, true, true, false, true, false, true] 3 [6] [] [[]] [3] := by
  exact certify [true, true, true, true, false, true, false, true] 3 [6] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_246 : claim [true, true, true, true, false, true, true, false] 4 [2, 4] [4] [[0], [1]] [1, 0] := by
  exact certify [true, true, true, true, false, true, true, false] 4 [2, 4] [4] [[0], [1]] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_247 : claim [true, true, true, true, false, true, true, true] 0 [] [] [] [] := by
  exact certify [true, true, true, true, false, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_248 : claim [true, true, true, true, true, false, false, false] 0 [] [] [] [] := by
  exact certify [true, true, true, true, true, false, false, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_249 : claim [true, true, true, true, true, false, false, true] 4 [3, 5] [4] [[0], [1]] [0, 1] := by
  exact certify [true, true, true, true, true, false, false, true] 4 [3, 5] [4] [[0], [1]] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_250 : claim [true, true, true, true, true, false, true, false] 3 [1] [] [[]] [3] := by
  exact certify [true, true, true, true, true, false, true, false] 3 [1] [] [[]] [3] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_251 : claim [true, true, true, true, true, false, true, true] 0 [] [] [] [] := by
  exact certify [true, true, true, true, true, false, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_252 : claim [true, true, true, true, true, true, false, false] 3 [0] [] [[]] [2] := by
  exact certify [true, true, true, true, true, true, false, false] 3 [0] [] [[]] [2] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_253 : claim [true, true, true, true, true, true, false, true] 0 [] [] [] [] := by
  exact certify [true, true, true, true, true, true, false, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_254 : claim [true, true, true, true, true, true, true, false] 0 [] [] [] [] := by
  exact certify [true, true, true, true, true, true, true, false] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_255 : claim [true, true, true, true, true, true, true, true] 0 [] [] [] [] := by
  exact certify [true, true, true, true, true, true, true, true] 0 [] [] [] [] rfl rfl rfl rfl rfl rfl rfl rfl
