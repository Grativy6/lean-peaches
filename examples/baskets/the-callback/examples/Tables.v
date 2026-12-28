From Stdlib Require Import Arith Bool List.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback.

Definition restore (w:Bits) : Bits := atB w 7 :: firstn 7 w.
Definition possibleIds (w:Bits) : Row :=
  filter (fun i=>mismatch (Protected i) (restore w) <? 3) Universe.
Definition statusId (w:Bits) (p:Row) : nat :=
  match p with
  | []=>0
  | i::r=>match mismatch (Protected i) (restore w) with
    | 0=>1
    | 1=>2
    | _=>match r with []=>3 | _=>4 end
    end
  end.
Definition answers (p q:Row) : History := map (fun i=>map (fun a=>Digit (Rate i a)) q) p.
Definition claim (w:Bits) (n:nat) (p q:Row) (a:History) (v:Row) :=
  length w=8 /\ possibleIds w=p /\ statusId w p=n /\
  Legal q /\ length q=length p-1 /\ CanAsk p q /\ answers p q=a /\ map KeyReply p=v.

Lemma certify (w:Bits) (n:nat) (p q:Row) (a:History) (v:Row)
    (s:length w=8) (h:possibleIds w=p) (b:statusId w p=n)
    (l:forallb (fun j=>andb (1<=?j) (j<=?7)) q=true) (k:length q=length p-1)
    (u:Separates p q=true) (c:answers p q=a) (d:map KeyReply p=v) :
    claim w n p q a v.
Proof.
  refine (conj s (conj h (conj b (conj _ (conj k (conj (proj1 (decision_law _ _) u) (conj c d))))))).
  intros j m. pose proof (proj1 (forallb_forall _ _) l j m) as t.
  rewrite andb_true_iff,!Nat.leb_le in t. exact t.
Qed.
Theorem case_0 : claim [false;false;false;false;false;false;false;false] 0 [] [] [] [].
Proof. exact (certify [false;false;false;false;false;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_1 : claim [false;false;false;false;false;false;false;true] 0 [] [] [] [].
Proof. exact (certify [false;false;false;false;false;false;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_2 : claim [false;false;false;false;false;false;true;false] 0 [] [] [] [].
Proof. exact (certify [false;false;false;false;false;false;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_3 : claim [false;false;false;false;false;false;true;true] 3 [7] [] [[]] [2].
Proof. exact (certify [false;false;false;false;false;false;true;true] 3 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_4 : claim [false;false;false;false;false;true;false;false] 0 [] [] [] [].
Proof. exact (certify [false;false;false;false;false;true;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_5 : claim [false;false;false;false;false;true;false;true] 3 [6] [] [[]] [3].
Proof. exact (certify [false;false;false;false;false;true;false;true] 3 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_6 : claim [false;false;false;false;false;true;true;false] 4 [2;4] [4] [[0];[1]] [1;0].
Proof. exact (certify [false;false;false;false;false;true;true;false] 4 [2;4] [4] [[0];[1]] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_7 : claim [false;false;false;false;false;true;true;true] 0 [] [] [] [].
Proof. exact (certify [false;false;false;false;false;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_8 : claim [false;false;false;false;true;false;false;false] 0 [] [] [] [].
Proof. exact (certify [false;false;false;false;true;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_9 : claim [false;false;false;false;true;false;false;true] 4 [3;5] [4] [[0];[1]] [0;1].
Proof. exact (certify [false;false;false;false;true;false;false;true] 4 [3;5] [4] [[0];[1]] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_10 : claim [false;false;false;false;true;false;true;false] 3 [1] [] [[]] [3].
Proof. exact (certify [false;false;false;false;true;false;true;false] 3 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_11 : claim [false;false;false;false;true;false;true;true] 0 [] [] [] [].
Proof. exact (certify [false;false;false;false;true;false;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_12 : claim [false;false;false;false;true;true;false;false] 3 [0] [] [[]] [2].
Proof. exact (certify [false;false;false;false;true;true;false;false] 3 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_13 : claim [false;false;false;false;true;true;false;true] 0 [] [] [] [].
Proof. exact (certify [false;false;false;false;true;true;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_14 : claim [false;false;false;false;true;true;true;false] 0 [] [] [] [].
Proof. exact (certify [false;false;false;false;true;true;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_15 : claim [false;false;false;false;true;true;true;true] 0 [] [] [] [].
Proof. exact (certify [false;false;false;false;true;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_16 : claim [false;false;false;true;false;false;false;false] 0 [] [] [] [].
Proof. exact (certify [false;false;false;true;false;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_17 : claim [false;false;false;true;false;false;false;true] 3 [5] [] [[]] [1].
Proof. exact (certify [false;false;false;true;false;false;false;true] 3 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_18 : claim [false;false;false;true;false;false;true;false] 4 [1;4] [2] [[0];[1]] [3;0].
Proof. exact (certify [false;false;false;true;false;false;true;false] 4 [1;4] [2] [[0];[1]] [3;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_19 : claim [false;false;false;true;false;false;true;true] 0 [] [] [] [].
Proof. exact (certify [false;false;false;true;false;false;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_20 : claim [false;false;false;true;false;true;false;false] 4 [0;4] [1] [[0];[1]] [2;0].
Proof. exact (certify [false;false;false;true;false;true;false;false] 4 [0;4] [1] [[0];[1]] [2;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_21 : claim [false;false;false;true;false;true;false;true] 0 [] [] [] [].
Proof. exact (certify [false;false;false;true;false;true;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_22 : claim [false;false;false;true;false;true;true;false] 2 [4] [] [[]] [0].
Proof. exact (certify [false;false;false;true;false;true;true;false] 2 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_23 : claim [false;false;false;true;false;true;true;true] 3 [4] [] [[]] [0].
Proof. exact (certify [false;false;false;true;false;true;true;true] 3 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_24 : claim [false;false;false;true;true;false;false;false] 4 [0;1;5] [1;2] [[0;1];[1;0];[0;0]] [2;3;1].
Proof. exact (certify [false;false;false;true;true;false;false;false] 4 [0;1;5] [1;2] [[0;1];[1;0];[0;0]] [2;3;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_25 : claim [false;false;false;true;true;false;false;true] 2 [5] [] [[]] [1].
Proof. exact (certify [false;false;false;true;true;false;false;true] 2 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_26 : claim [false;false;false;true;true;false;true;false] 2 [1] [] [[]] [3].
Proof. exact (certify [false;false;false;true;true;false;true;false] 2 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_27 : claim [false;false;false;true;true;false;true;true] 4 [1;5] [1] [[1];[0]] [3;1].
Proof. exact (certify [false;false;false;true;true;false;true;true] 4 [1;5] [1] [[1];[0]] [3;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_28 : claim [false;false;false;true;true;true;false;false] 2 [0] [] [[]] [2].
Proof. exact (certify [false;false;false;true;true;true;false;false] 2 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_29 : claim [false;false;false;true;true;true;false;true] 4 [0;5] [2] [[1];[0]] [2;1].
Proof. exact (certify [false;false;false;true;true;true;false;true] 4 [0;5] [2] [[1];[0]] [2;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_30 : claim [false;false;false;true;true;true;true;false] 4 [0;1;4] [1;2] [[0;1];[1;0];[1;1]] [2;3;0].
Proof. exact (certify [false;false;false;true;true;true;true;false] 4 [0;1;4] [1;2] [[0;1];[1;0];[1;1]] [2;3;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_31 : claim [false;false;false;true;true;true;true;true] 0 [] [] [] [].
Proof. exact (certify [false;false;false;true;true;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_32 : claim [false;false;true;false;false;false;false;false] 0 [] [] [] [].
Proof. exact (certify [false;false;true;false;false;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_33 : claim [false;false;true;false;false;false;false;true] 4 [3;6] [2] [[0];[1]] [0;3].
Proof. exact (certify [false;false;true;false;false;false;false;true] 4 [3;6] [2] [[0];[1]] [0;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_34 : claim [false;false;true;false;false;false;true;false] 3 [2] [] [[]] [1].
Proof. exact (certify [false;false;true;false;false;false;true;false] 3 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_35 : claim [false;false;true;false;false;false;true;true] 0 [] [] [] [].
Proof. exact (certify [false;false;true;false;false;false;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_36 : claim [false;false;true;false;false;true;false;false] 4 [0;2;6] [1;3] [[0;1];[1;0];[0;0]] [2;1;3].
Proof. exact (certify [false;false;true;false;false;true;false;false] 4 [0;2;6] [1;3] [[0;1];[1;0];[0;0]] [2;1;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_37 : claim [false;false;true;false;false;true;false;true] 2 [6] [] [[]] [3].
Proof. exact (certify [false;false;true;false;false;true;false;true] 2 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_38 : claim [false;false;true;false;false;true;true;false] 2 [2] [] [[]] [1].
Proof. exact (certify [false;false;true;false;false;true;true;false] 2 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_39 : claim [false;false;true;false;false;true;true;true] 4 [2;6] [1] [[1];[0]] [1;3].
Proof. exact (certify [false;false;true;false;false;true;true;true] 4 [2;6] [1] [[1];[0]] [1;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_40 : claim [false;false;true;false;true;false;false;false] 4 [0;3] [2] [[1];[0]] [2;0].
Proof. exact (certify [false;false;true;false;true;false;false;false] 4 [0;3] [2] [[1];[0]] [2;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_41 : claim [false;false;true;false;true;false;false;true] 2 [3] [] [[]] [0].
Proof. exact (certify [false;false;true;false;true;false;false;true] 2 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_42 : claim [false;false;true;false;true;false;true;false] 0 [] [] [] [].
Proof. exact (certify [false;false;true;false;true;false;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_43 : claim [false;false;true;false;true;false;true;true] 3 [3] [] [[]] [0].
Proof. exact (certify [false;false;true;false;true;false;true;true] 3 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_44 : claim [false;false;true;false;true;true;false;false] 2 [0] [] [[]] [2].
Proof. exact (certify [false;false;true;false;true;true;false;false] 2 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_45 : claim [false;false;true;false;true;true;false;true] 4 [0;3;6] [2;3] [[1;1];[0;1];[1;0]] [2;0;3].
Proof. exact (certify [false;false;true;false;true;true;false;true] 4 [0;3;6] [2;3] [[1;1];[0;1];[1;0]] [2;0;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_46 : claim [false;false;true;false;true;true;true;false] 4 [0;2] [1] [[0];[1]] [2;1].
Proof. exact (certify [false;false;true;false;true;true;true;false] 4 [0;2] [1] [[0];[1]] [2;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_47 : claim [false;false;true;false;true;true;true;true] 0 [] [] [] [].
Proof. exact (certify [false;false;true;false;true;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_48 : claim [false;false;true;true;false;false;false;false] 3 [0] [] [[]] [2].
Proof. exact (certify [false;false;true;true;false;false;false;false] 3 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_49 : claim [false;false;true;true;false;false;false;true] 0 [] [] [] [].
Proof. exact (certify [false;false;true;true;false;false;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_50 : claim [false;false;true;true;false;false;true;false] 0 [] [] [] [].
Proof. exact (certify [false;false;true;true;false;false;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_51 : claim [false;false;true;true;false;false;true;true] 0 [] [] [] [].
Proof. exact (certify [false;false;true;true;false;false;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_52 : claim [false;false;true;true;false;true;false;false] 2 [0] [] [[]] [2].
Proof. exact (certify [false;false;true;true;false;true;false;false] 2 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_53 : claim [false;false;true;true;false;true;false;true] 4 [0;6] [3] [[1];[0]] [2;3].
Proof. exact (certify [false;false;true;true;false;true;false;true] 4 [0;6] [3] [[1];[0]] [2;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_54 : claim [false;false;true;true;false;true;true;false] 4 [0;2;4] [1;4] [[0;1];[1;0];[1;1]] [2;1;0].
Proof. exact (certify [false;false;true;true;false;true;true;false] 4 [0;2;4] [1;4] [[0;1];[1;0];[1;1]] [2;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_55 : claim [false;false;true;true;false;true;true;true] 0 [] [] [] [].
Proof. exact (certify [false;false;true;true;false;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_56 : claim [false;false;true;true;true;false;false;false] 2 [0] [] [[]] [2].
Proof. exact (certify [false;false;true;true;true;false;false;false] 2 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_57 : claim [false;false;true;true;true;false;false;true] 4 [0;3;5] [2;4] [[1;1];[0;0];[0;1]] [2;0;1].
Proof. exact (certify [false;false;true;true;true;false;false;true] 4 [0;3;5] [2;4] [[1;1];[0;0];[0;1]] [2;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_58 : claim [false;false;true;true;true;false;true;false] 4 [0;1] [1] [[0];[1]] [2;3].
Proof. exact (certify [false;false;true;true;true;false;true;false] 4 [0;1] [1] [[0];[1]] [2;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_59 : claim [false;false;true;true;true;false;true;true] 0 [] [] [] [].
Proof. exact (certify [false;false;true;true;true;false;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_60 : claim [false;false;true;true;true;true;false;false] 1 [0] [] [[]] [2].
Proof. exact (certify [false;false;true;true;true;true;false;false] 1 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_61 : claim [false;false;true;true;true;true;false;true] 2 [0] [] [[]] [2].
Proof. exact (certify [false;false;true;true;true;true;false;true] 2 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_62 : claim [false;false;true;true;true;true;true;false] 2 [0] [] [[]] [2].
Proof. exact (certify [false;false;true;true;true;true;true;false] 2 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_63 : claim [false;false;true;true;true;true;true;true] 3 [0] [] [[]] [2].
Proof. exact (certify [false;false;true;true;true;true;true;true] 3 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_64 : claim [false;true;false;false;false;false;false;false] 0 [] [] [] [].
Proof. exact (certify [false;true;false;false;false;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_65 : claim [false;true;false;false;false;false;false;true] 4 [3;7] [1] [[0];[1]] [0;2].
Proof. exact (certify [false;true;false;false;false;false;false;true] 4 [3;7] [1] [[0];[1]] [0;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_66 : claim [false;true;false;false;false;false;true;false] 4 [1;2;7] [2;3] [[0;1];[1;0];[0;0]] [3;1;2].
Proof. exact (certify [false;true;false;false;false;false;true;false] 4 [1;2;7] [2;3] [[0;1];[1;0];[0;0]] [3;1;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_67 : claim [false;true;false;false;false;false;true;true] 2 [7] [] [[]] [2].
Proof. exact (certify [false;true;false;false;false;false;true;true] 2 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_68 : claim [false;true;false;false;false;true;false;false] 3 [2] [] [[]] [1].
Proof. exact (certify [false;true;false;false;false;true;false;false] 3 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_69 : claim [false;true;false;false;false;true;false;true] 0 [] [] [] [].
Proof. exact (certify [false;true;false;false;false;true;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_70 : claim [false;true;false;false;false;true;true;false] 2 [2] [] [[]] [1].
Proof. exact (certify [false;true;false;false;false;true;true;false] 2 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_71 : claim [false;true;false;false;false;true;true;true] 4 [2;7] [2] [[1];[0]] [1;2].
Proof. exact (certify [false;true;false;false;false;true;true;true] 4 [2;7] [2] [[1];[0]] [1;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_72 : claim [false;true;false;false;true;false;false;false] 4 [1;3] [1] [[1];[0]] [3;0].
Proof. exact (certify [false;true;false;false;true;false;false;false] 4 [1;3] [1] [[1];[0]] [3;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_73 : claim [false;true;false;false;true;false;false;true] 2 [3] [] [[]] [0].
Proof. exact (certify [false;true;false;false;true;false;false;true] 2 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_74 : claim [false;true;false;false;true;false;true;false] 2 [1] [] [[]] [3].
Proof. exact (certify [false;true;false;false;true;false;true;false] 2 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_75 : claim [false;true;false;false;true;false;true;true] 4 [1;3;7] [1;3] [[1;1];[0;1];[1;0]] [3;0;2].
Proof. exact (certify [false;true;false;false;true;false;true;true] 4 [1;3;7] [1;3] [[1;1];[0;1];[1;0]] [3;0;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_76 : claim [false;true;false;false;true;true;false;false] 0 [] [] [] [].
Proof. exact (certify [false;true;false;false;true;true;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_77 : claim [false;true;false;false;true;true;false;true] 3 [3] [] [[]] [0].
Proof. exact (certify [false;true;false;false;true;true;false;true] 3 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_78 : claim [false;true;false;false;true;true;true;false] 4 [1;2] [2] [[0];[1]] [3;1].
Proof. exact (certify [false;true;false;false;true;true;true;false] 4 [1;2] [2] [[0];[1]] [3;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_79 : claim [false;true;false;false;true;true;true;true] 0 [] [] [] [].
Proof. exact (certify [false;true;false;false;true;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_80 : claim [false;true;false;true;false;false;false;false] 3 [1] [] [[]] [3].
Proof. exact (certify [false;true;false;true;false;false;false;false] 3 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_81 : claim [false;true;false;true;false;false;false;true] 0 [] [] [] [].
Proof. exact (certify [false;true;false;true;false;false;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_82 : claim [false;true;false;true;false;false;true;false] 2 [1] [] [[]] [3].
Proof. exact (certify [false;true;false;true;false;false;true;false] 2 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_83 : claim [false;true;false;true;false;false;true;true] 4 [1;7] [3] [[1];[0]] [3;2].
Proof. exact (certify [false;true;false;true;false;false;true;true] 4 [1;7] [3] [[1];[0]] [3;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_84 : claim [false;true;false;true;false;true;false;false] 0 [] [] [] [].
Proof. exact (certify [false;true;false;true;false;true;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_85 : claim [false;true;false;true;false;true;false;true] 0 [] [] [] [].
Proof. exact (certify [false;true;false;true;false;true;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_86 : claim [false;true;false;true;false;true;true;false] 4 [1;2;4] [2;4] [[0;1];[1;0];[1;1]] [3;1;0].
Proof. exact (certify [false;true;false;true;false;true;true;false] 4 [1;2;4] [2;4] [[0;1];[1;0];[1;1]] [3;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_87 : claim [false;true;false;true;false;true;true;true] 0 [] [] [] [].
Proof. exact (certify [false;true;false;true;false;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_88 : claim [false;true;false;true;true;false;false;false] 2 [1] [] [[]] [3].
Proof. exact (certify [false;true;false;true;true;false;false;false] 2 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_89 : claim [false;true;false;true;true;false;false;true] 4 [1;3;5] [1;4] [[1;1];[0;0];[0;1]] [3;0;1].
Proof. exact (certify [false;true;false;true;true;false;false;true] 4 [1;3;5] [1;4] [[1;1];[0;0];[0;1]] [3;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_90 : claim [false;true;false;true;true;false;true;false] 1 [1] [] [[]] [3].
Proof. exact (certify [false;true;false;true;true;false;true;false] 1 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_91 : claim [false;true;false;true;true;false;true;true] 2 [1] [] [[]] [3].
Proof. exact (certify [false;true;false;true;true;false;true;true] 2 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_92 : claim [false;true;false;true;true;true;false;false] 4 [0;1] [1] [[0];[1]] [2;3].
Proof. exact (certify [false;true;false;true;true;true;false;false] 4 [0;1] [1] [[0];[1]] [2;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_93 : claim [false;true;false;true;true;true;false;true] 0 [] [] [] [].
Proof. exact (certify [false;true;false;true;true;true;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_94 : claim [false;true;false;true;true;true;true;false] 2 [1] [] [[]] [3].
Proof. exact (certify [false;true;false;true;true;true;true;false] 2 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_95 : claim [false;true;false;true;true;true;true;true] 3 [1] [] [[]] [3].
Proof. exact (certify [false;true;false;true;true;true;true;true] 3 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_96 : claim [false;true;true;false;false;false;false;false] 4 [2;3] [1] [[1];[0]] [1;0].
Proof. exact (certify [false;true;true;false;false;false;false;false] 4 [2;3] [1] [[1];[0]] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_97 : claim [false;true;true;false;false;false;false;true] 2 [3] [] [[]] [0].
Proof. exact (certify [false;true;true;false;false;false;false;true] 2 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_98 : claim [false;true;true;false;false;false;true;false] 2 [2] [] [[]] [1].
Proof. exact (certify [false;true;true;false;false;false;true;false] 2 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_99 : claim [false;true;true;false;false;false;true;true] 4 [2;3;7] [1;2] [[1;1];[0;0];[1;0]] [1;0;2].
Proof. exact (certify [false;true;true;false;false;false;true;true] 4 [2;3;7] [1;2] [[1;1];[0;0];[1;0]] [1;0;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_100 : claim [false;true;true;false;false;true;false;false] 2 [2] [] [[]] [1].
Proof. exact (certify [false;true;true;false;false;true;false;false] 2 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_101 : claim [false;true;true;false;false;true;false;true] 4 [2;3;6] [1;2] [[1;1];[0;0];[0;1]] [1;0;3].
Proof. exact (certify [false;true;true;false;false;true;false;true] 4 [2;3;6] [1;2] [[1;1];[0;0];[0;1]] [1;0;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_102 : claim [false;true;true;false;false;true;true;false] 1 [2] [] [[]] [1].
Proof. exact (certify [false;true;true;false;false;true;true;false] 1 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_103 : claim [false;true;true;false;false;true;true;true] 2 [2] [] [[]] [1].
Proof. exact (certify [false;true;true;false;false;true;true;true] 2 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_104 : claim [false;true;true;false;true;false;false;false] 2 [3] [] [[]] [0].
Proof. exact (certify [false;true;true;false;true;false;false;false] 2 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_105 : claim [false;true;true;false;true;false;false;true] 1 [3] [] [[]] [0].
Proof. exact (certify [false;true;true;false;true;false;false;true] 1 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_106 : claim [false;true;true;false;true;false;true;false] 4 [1;2;3] [1;2] [[1;0];[1;1];[0;0]] [3;1;0].
Proof. exact (certify [false;true;true;false;true;false;true;false] 4 [1;2;3] [1;2] [[1;0];[1;1];[0;0]] [3;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_107 : claim [false;true;true;false;true;false;true;true] 2 [3] [] [[]] [0].
Proof. exact (certify [false;true;true;false;true;false;true;true] 2 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_108 : claim [false;true;true;false;true;true;false;false] 4 [0;2;3] [1;2] [[0;1];[1;1];[0;0]] [2;1;0].
Proof. exact (certify [false;true;true;false;true;true;false;false] 4 [0;2;3] [1;2] [[0;1];[1;1];[0;0]] [2;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_109 : claim [false;true;true;false;true;true;false;true] 2 [3] [] [[]] [0].
Proof. exact (certify [false;true;true;false;true;true;false;true] 2 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_110 : claim [false;true;true;false;true;true;true;false] 2 [2] [] [[]] [1].
Proof. exact (certify [false;true;true;false;true;true;true;false] 2 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_111 : claim [false;true;true;false;true;true;true;true] 4 [2;3] [1] [[1];[0]] [1;0].
Proof. exact (certify [false;true;true;false;true;true;true;true] 4 [2;3] [1] [[1];[0]] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_112 : claim [false;true;true;true;false;false;false;false] 0 [] [] [] [].
Proof. exact (certify [false;true;true;true;false;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_113 : claim [false;true;true;true;false;false;false;true] 3 [3] [] [[]] [0].
Proof. exact (certify [false;true;true;true;false;false;false;true] 3 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_114 : claim [false;true;true;true;false;false;true;false] 4 [1;2] [2] [[0];[1]] [3;1].
Proof. exact (certify [false;true;true;true;false;false;true;false] 4 [1;2] [2] [[0];[1]] [3;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_115 : claim [false;true;true;true;false;false;true;true] 0 [] [] [] [].
Proof. exact (certify [false;true;true;true;false;false;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_116 : claim [false;true;true;true;false;true;false;false] 4 [0;2] [1] [[0];[1]] [2;1].
Proof. exact (certify [false;true;true;true;false;true;false;false] 4 [0;2] [1] [[0];[1]] [2;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_117 : claim [false;true;true;true;false;true;false;true] 0 [] [] [] [].
Proof. exact (certify [false;true;true;true;false;true;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_118 : claim [false;true;true;true;false;true;true;false] 2 [2] [] [[]] [1].
Proof. exact (certify [false;true;true;true;false;true;true;false] 2 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_119 : claim [false;true;true;true;false;true;true;true] 3 [2] [] [[]] [1].
Proof. exact (certify [false;true;true;true;false;true;true;true] 3 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_120 : claim [false;true;true;true;true;false;false;false] 4 [0;1;3] [1;2] [[0;1];[1;0];[0;0]] [2;3;0].
Proof. exact (certify [false;true;true;true;true;false;false;false] 4 [0;1;3] [1;2] [[0;1];[1;0];[0;0]] [2;3;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_121 : claim [false;true;true;true;true;false;false;true] 2 [3] [] [[]] [0].
Proof. exact (certify [false;true;true;true;true;false;false;true] 2 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_122 : claim [false;true;true;true;true;false;true;false] 2 [1] [] [[]] [3].
Proof. exact (certify [false;true;true;true;true;false;true;false] 2 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_123 : claim [false;true;true;true;true;false;true;true] 4 [1;3] [1] [[1];[0]] [3;0].
Proof. exact (certify [false;true;true;true;true;false;true;true] 4 [1;3] [1] [[1];[0]] [3;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_124 : claim [false;true;true;true;true;true;false;false] 2 [0] [] [[]] [2].
Proof. exact (certify [false;true;true;true;true;true;false;false] 2 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_125 : claim [false;true;true;true;true;true;false;true] 4 [0;3] [2] [[1];[0]] [2;0].
Proof. exact (certify [false;true;true;true;true;true;false;true] 4 [0;3] [2] [[1];[0]] [2;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_126 : claim [false;true;true;true;true;true;true;false] 4 [0;1;2] [1;2] [[0;1];[1;0];[1;1]] [2;3;1].
Proof. exact (certify [false;true;true;true;true;true;true;false] 4 [0;1;2] [1;2] [[0;1];[1;0];[1;1]] [2;3;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_127 : claim [false;true;true;true;true;true;true;true] 0 [] [] [] [].
Proof. exact (certify [false;true;true;true;true;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_128 : claim [true;false;false;false;false;false;false;false] 0 [] [] [] [].
Proof. exact (certify [true;false;false;false;false;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_129 : claim [true;false;false;false;false;false;false;true] 4 [5;6;7] [1;2] [[0;0];[0;1];[1;0]] [1;3;2].
Proof. exact (certify [true;false;false;false;false;false;false;true] 4 [5;6;7] [1;2] [[0;0];[0;1];[1;0]] [1;3;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_130 : claim [true;false;false;false;false;false;true;false] 4 [4;7] [2] [[1];[0]] [0;2].
Proof. exact (certify [true;false;false;false;false;false;true;false] 4 [4;7] [2] [[1];[0]] [0;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_131 : claim [true;false;false;false;false;false;true;true] 2 [7] [] [[]] [2].
Proof. exact (certify [true;false;false;false;false;false;true;true] 2 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_132 : claim [true;false;false;false;false;true;false;false] 4 [4;6] [1] [[1];[0]] [0;3].
Proof. exact (certify [true;false;false;false;false;true;false;false] 4 [4;6] [1] [[1];[0]] [0;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_133 : claim [true;false;false;false;false;true;false;true] 2 [6] [] [[]] [3].
Proof. exact (certify [true;false;false;false;false;true;false;true] 2 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_134 : claim [true;false;false;false;false;true;true;false] 2 [4] [] [[]] [0].
Proof. exact (certify [true;false;false;false;false;true;true;false] 2 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_135 : claim [true;false;false;false;false;true;true;true] 4 [4;6;7] [1;2] [[1;1];[0;1];[1;0]] [0;3;2].
Proof. exact (certify [true;false;false;false;false;true;true;true] 4 [4;6;7] [1;2] [[1;1];[0;1];[1;0]] [0;3;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_136 : claim [true;false;false;false;true;false;false;false] 3 [5] [] [[]] [1].
Proof. exact (certify [true;false;false;false;true;false;false;false] 3 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_137 : claim [true;false;false;false;true;false;false;true] 2 [5] [] [[]] [1].
Proof. exact (certify [true;false;false;false;true;false;false;true] 2 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_138 : claim [true;false;false;false;true;false;true;false] 0 [] [] [] [].
Proof. exact (certify [true;false;false;false;true;false;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_139 : claim [true;false;false;false;true;false;true;true] 4 [5;7] [1] [[0];[1]] [1;2].
Proof. exact (certify [true;false;false;false;true;false;true;true] 4 [5;7] [1] [[0];[1]] [1;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_140 : claim [true;false;false;false;true;true;false;false] 0 [] [] [] [].
Proof. exact (certify [true;false;false;false;true;true;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_141 : claim [true;false;false;false;true;true;false;true] 4 [5;6] [2] [[0];[1]] [1;3].
Proof. exact (certify [true;false;false;false;true;true;false;true] 4 [5;6] [2] [[0];[1]] [1;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_142 : claim [true;false;false;false;true;true;true;false] 3 [4] [] [[]] [0].
Proof. exact (certify [true;false;false;false;true;true;true;false] 3 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_143 : claim [true;false;false;false;true;true;true;true] 0 [] [] [] [].
Proof. exact (certify [true;false;false;false;true;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_144 : claim [true;false;false;true;false;false;false;false] 4 [4;5] [1] [[1];[0]] [0;1].
Proof. exact (certify [true;false;false;true;false;false;false;false] 4 [4;5] [1] [[1];[0]] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_145 : claim [true;false;false;true;false;false;false;true] 2 [5] [] [[]] [1].
Proof. exact (certify [true;false;false;true;false;false;false;true] 2 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_146 : claim [true;false;false;true;false;false;true;false] 2 [4] [] [[]] [0].
Proof. exact (certify [true;false;false;true;false;false;true;false] 2 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_147 : claim [true;false;false;true;false;false;true;true] 4 [4;5;7] [1;2] [[1;1];[0;0];[1;0]] [0;1;2].
Proof. exact (certify [true;false;false;true;false;false;true;true] 4 [4;5;7] [1;2] [[1;1];[0;0];[1;0]] [0;1;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_148 : claim [true;false;false;true;false;true;false;false] 2 [4] [] [[]] [0].
Proof. exact (certify [true;false;false;true;false;true;false;false] 2 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_149 : claim [true;false;false;true;false;true;false;true] 4 [4;5;6] [1;2] [[1;1];[0;0];[0;1]] [0;1;3].
Proof. exact (certify [true;false;false;true;false;true;false;true] 4 [4;5;6] [1;2] [[1;1];[0;0];[0;1]] [0;1;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_150 : claim [true;false;false;true;false;true;true;false] 1 [4] [] [[]] [0].
Proof. exact (certify [true;false;false;true;false;true;true;false] 1 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_151 : claim [true;false;false;true;false;true;true;true] 2 [4] [] [[]] [0].
Proof. exact (certify [true;false;false;true;false;true;true;true] 2 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_152 : claim [true;false;false;true;true;false;false;false] 2 [5] [] [[]] [1].
Proof. exact (certify [true;false;false;true;true;false;false;false] 2 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_153 : claim [true;false;false;true;true;false;false;true] 1 [5] [] [[]] [1].
Proof. exact (certify [true;false;false;true;true;false;false;true] 1 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_154 : claim [true;false;false;true;true;false;true;false] 4 [1;4;5] [1;2] [[1;0];[1;1];[0;0]] [3;0;1].
Proof. exact (certify [true;false;false;true;true;false;true;false] 4 [1;4;5] [1;2] [[1;0];[1;1];[0;0]] [3;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_155 : claim [true;false;false;true;true;false;true;true] 2 [5] [] [[]] [1].
Proof. exact (certify [true;false;false;true;true;false;true;true] 2 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_156 : claim [true;false;false;true;true;true;false;false] 4 [0;4;5] [1;2] [[0;1];[1;1];[0;0]] [2;0;1].
Proof. exact (certify [true;false;false;true;true;true;false;false] 4 [0;4;5] [1;2] [[0;1];[1;1];[0;0]] [2;0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_157 : claim [true;false;false;true;true;true;false;true] 2 [5] [] [[]] [1].
Proof. exact (certify [true;false;false;true;true;true;false;true] 2 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_158 : claim [true;false;false;true;true;true;true;false] 2 [4] [] [[]] [0].
Proof. exact (certify [true;false;false;true;true;true;true;false] 2 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_159 : claim [true;false;false;true;true;true;true;true] 4 [4;5] [1] [[1];[0]] [0;1].
Proof. exact (certify [true;false;false;true;true;true;true;true] 4 [4;5] [1] [[1];[0]] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_160 : claim [true;false;true;false;false;false;false;false] 3 [6] [] [[]] [3].
Proof. exact (certify [true;false;true;false;false;false;false;false] 3 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_161 : claim [true;false;true;false;false;false;false;true] 2 [6] [] [[]] [3].
Proof. exact (certify [true;false;true;false;false;false;false;true] 2 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_162 : claim [true;false;true;false;false;false;true;false] 0 [] [] [] [].
Proof. exact (certify [true;false;true;false;false;false;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_163 : claim [true;false;true;false;false;false;true;true] 4 [6;7] [1] [[0];[1]] [3;2].
Proof. exact (certify [true;false;true;false;false;false;true;true] 4 [6;7] [1] [[0];[1]] [3;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_164 : claim [true;false;true;false;false;true;false;false] 2 [6] [] [[]] [3].
Proof. exact (certify [true;false;true;false;false;true;false;false] 2 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_165 : claim [true;false;true;false;false;true;false;true] 1 [6] [] [[]] [3].
Proof. exact (certify [true;false;true;false;false;true;false;true] 1 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_166 : claim [true;false;true;false;false;true;true;false] 4 [2;4;6] [1;4] [[1;0];[1;1];[0;0]] [1;0;3].
Proof. exact (certify [true;false;true;false;false;true;true;false] 4 [2;4;6] [1;4] [[1;0];[1;1];[0;0]] [1;0;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_167 : claim [true;false;true;false;false;true;true;true] 2 [6] [] [[]] [3].
Proof. exact (certify [true;false;true;false;false;true;true;true] 2 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_168 : claim [true;false;true;false;true;false;false;false] 0 [] [] [] [].
Proof. exact (certify [true;false;true;false;true;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_169 : claim [true;false;true;false;true;false;false;true] 4 [3;5;6] [2;4] [[0;0];[0;1];[1;0]] [0;1;3].
Proof. exact (certify [true;false;true;false;true;false;false;true] 4 [3;5;6] [2;4] [[0;0];[0;1];[1;0]] [0;1;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_170 : claim [true;false;true;false;true;false;true;false] 0 [] [] [] [].
Proof. exact (certify [true;false;true;false;true;false;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_171 : claim [true;false;true;false;true;false;true;true] 0 [] [] [] [].
Proof. exact (certify [true;false;true;false;true;false;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_172 : claim [true;false;true;false;true;true;false;false] 4 [0;6] [3] [[1];[0]] [2;3].
Proof. exact (certify [true;false;true;false;true;true;false;false] 4 [0;6] [3] [[1];[0]] [2;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_173 : claim [true;false;true;false;true;true;false;true] 2 [6] [] [[]] [3].
Proof. exact (certify [true;false;true;false;true;true;false;true] 2 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_174 : claim [true;false;true;false;true;true;true;false] 0 [] [] [] [].
Proof. exact (certify [true;false;true;false;true;true;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_175 : claim [true;false;true;false;true;true;true;true] 3 [6] [] [[]] [3].
Proof. exact (certify [true;false;true;false;true;true;true;true] 3 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_176 : claim [true;false;true;true;false;false;false;false] 0 [] [] [] [].
Proof. exact (certify [true;false;true;true;false;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_177 : claim [true;false;true;true;false;false;false;true] 4 [5;6] [2] [[0];[1]] [1;3].
Proof. exact (certify [true;false;true;true;false;false;false;true] 4 [5;6] [2] [[0];[1]] [1;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_178 : claim [true;false;true;true;false;false;true;false] 3 [4] [] [[]] [0].
Proof. exact (certify [true;false;true;true;false;false;true;false] 3 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_179 : claim [true;false;true;true;false;false;true;true] 0 [] [] [] [].
Proof. exact (certify [true;false;true;true;false;false;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_180 : claim [true;false;true;true;false;true;false;false] 4 [0;4;6] [1;3] [[0;1];[1;0];[0;0]] [2;0;3].
Proof. exact (certify [true;false;true;true;false;true;false;false] 4 [0;4;6] [1;3] [[0;1];[1;0];[0;0]] [2;0;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_181 : claim [true;false;true;true;false;true;false;true] 2 [6] [] [[]] [3].
Proof. exact (certify [true;false;true;true;false;true;false;true] 2 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_182 : claim [true;false;true;true;false;true;true;false] 2 [4] [] [[]] [0].
Proof. exact (certify [true;false;true;true;false;true;true;false] 2 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_183 : claim [true;false;true;true;false;true;true;true] 4 [4;6] [1] [[1];[0]] [0;3].
Proof. exact (certify [true;false;true;true;false;true;true;true] 4 [4;6] [1] [[1];[0]] [0;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_184 : claim [true;false;true;true;true;false;false;false] 4 [0;5] [2] [[1];[0]] [2;1].
Proof. exact (certify [true;false;true;true;true;false;false;false] 4 [0;5] [2] [[1];[0]] [2;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_185 : claim [true;false;true;true;true;false;false;true] 2 [5] [] [[]] [1].
Proof. exact (certify [true;false;true;true;true;false;false;true] 2 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_186 : claim [true;false;true;true;true;false;true;false] 0 [] [] [] [].
Proof. exact (certify [true;false;true;true;true;false;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_187 : claim [true;false;true;true;true;false;true;true] 3 [5] [] [[]] [1].
Proof. exact (certify [true;false;true;true;true;false;true;true] 3 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_188 : claim [true;false;true;true;true;true;false;false] 2 [0] [] [[]] [2].
Proof. exact (certify [true;false;true;true;true;true;false;false] 2 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_189 : claim [true;false;true;true;true;true;false;true] 4 [0;5;6] [2;3] [[1;1];[0;1];[1;0]] [2;1;3].
Proof. exact (certify [true;false;true;true;true;true;false;true] 4 [0;5;6] [2;3] [[1;1];[0;1];[1;0]] [2;1;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_190 : claim [true;false;true;true;true;true;true;false] 4 [0;4] [1] [[0];[1]] [2;0].
Proof. exact (certify [true;false;true;true;true;true;true;false] 4 [0;4] [1] [[0];[1]] [2;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_191 : claim [true;false;true;true;true;true;true;true] 0 [] [] [] [].
Proof. exact (certify [true;false;true;true;true;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_192 : claim [true;true;false;false;false;false;false;false] 3 [7] [] [[]] [2].
Proof. exact (certify [true;true;false;false;false;false;false;false] 3 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_193 : claim [true;true;false;false;false;false;false;true] 2 [7] [] [[]] [2].
Proof. exact (certify [true;true;false;false;false;false;false;true] 2 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_194 : claim [true;true;false;false;false;false;true;false] 2 [7] [] [[]] [2].
Proof. exact (certify [true;true;false;false;false;false;true;false] 2 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_195 : claim [true;true;false;false;false;false;true;true] 1 [7] [] [[]] [2].
Proof. exact (certify [true;true;false;false;false;false;true;true] 1 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_196 : claim [true;true;false;false;false;true;false;false] 0 [] [] [] [].
Proof. exact (certify [true;true;false;false;false;true;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_197 : claim [true;true;false;false;false;true;false;true] 4 [6;7] [1] [[0];[1]] [3;2].
Proof. exact (certify [true;true;false;false;false;true;false;true] 4 [6;7] [1] [[0];[1]] [3;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_198 : claim [true;true;false;false;false;true;true;false] 4 [2;4;7] [2;4] [[1;0];[1;1];[0;0]] [1;0;2].
Proof. exact (certify [true;true;false;false;false;true;true;false] 4 [2;4;7] [2;4] [[1;0];[1;1];[0;0]] [1;0;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_199 : claim [true;true;false;false;false;true;true;true] 2 [7] [] [[]] [2].
Proof. exact (certify [true;true;false;false;false;true;true;true] 2 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_200 : claim [true;true;false;false;true;false;false;false] 0 [] [] [] [].
Proof. exact (certify [true;true;false;false;true;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_201 : claim [true;true;false;false;true;false;false;true] 4 [3;5;7] [1;4] [[0;0];[0;1];[1;0]] [0;1;2].
Proof. exact (certify [true;true;false;false;true;false;false;true] 4 [3;5;7] [1;4] [[0;0];[0;1];[1;0]] [0;1;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_202 : claim [true;true;false;false;true;false;true;false] 4 [1;7] [3] [[1];[0]] [3;2].
Proof. exact (certify [true;true;false;false;true;false;true;false] 4 [1;7] [3] [[1];[0]] [3;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_203 : claim [true;true;false;false;true;false;true;true] 2 [7] [] [[]] [2].
Proof. exact (certify [true;true;false;false;true;false;true;true] 2 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_204 : claim [true;true;false;false;true;true;false;false] 0 [] [] [] [].
Proof. exact (certify [true;true;false;false;true;true;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_205 : claim [true;true;false;false;true;true;false;true] 0 [] [] [] [].
Proof. exact (certify [true;true;false;false;true;true;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_206 : claim [true;true;false;false;true;true;true;false] 0 [] [] [] [].
Proof. exact (certify [true;true;false;false;true;true;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_207 : claim [true;true;false;false;true;true;true;true] 3 [7] [] [[]] [2].
Proof. exact (certify [true;true;false;false;true;true;true;true] 3 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_208 : claim [true;true;false;true;false;false;false;false] 0 [] [] [] [].
Proof. exact (certify [true;true;false;true;false;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_209 : claim [true;true;false;true;false;false;false;true] 4 [5;7] [1] [[0];[1]] [1;2].
Proof. exact (certify [true;true;false;true;false;false;false;true] 4 [5;7] [1] [[0];[1]] [1;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_210 : claim [true;true;false;true;false;false;true;false] 4 [1;4;7] [2;3] [[0;1];[1;0];[0;0]] [3;0;2].
Proof. exact (certify [true;true;false;true;false;false;true;false] 4 [1;4;7] [2;3] [[0;1];[1;0];[0;0]] [3;0;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_211 : claim [true;true;false;true;false;false;true;true] 2 [7] [] [[]] [2].
Proof. exact (certify [true;true;false;true;false;false;true;true] 2 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_212 : claim [true;true;false;true;false;true;false;false] 3 [4] [] [[]] [0].
Proof. exact (certify [true;true;false;true;false;true;false;false] 3 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_213 : claim [true;true;false;true;false;true;false;true] 0 [] [] [] [].
Proof. exact (certify [true;true;false;true;false;true;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_214 : claim [true;true;false;true;false;true;true;false] 2 [4] [] [[]] [0].
Proof. exact (certify [true;true;false;true;false;true;true;false] 2 [4] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_215 : claim [true;true;false;true;false;true;true;true] 4 [4;7] [2] [[1];[0]] [0;2].
Proof. exact (certify [true;true;false;true;false;true;true;true] 4 [4;7] [2] [[1];[0]] [0;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_216 : claim [true;true;false;true;true;false;false;false] 4 [1;5] [1] [[1];[0]] [3;1].
Proof. exact (certify [true;true;false;true;true;false;false;false] 4 [1;5] [1] [[1];[0]] [3;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_217 : claim [true;true;false;true;true;false;false;true] 2 [5] [] [[]] [1].
Proof. exact (certify [true;true;false;true;true;false;false;true] 2 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_218 : claim [true;true;false;true;true;false;true;false] 2 [1] [] [[]] [3].
Proof. exact (certify [true;true;false;true;true;false;true;false] 2 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_219 : claim [true;true;false;true;true;false;true;true] 4 [1;5;7] [1;3] [[1;1];[0;1];[1;0]] [3;1;2].
Proof. exact (certify [true;true;false;true;true;false;true;true] 4 [1;5;7] [1;3] [[1;1];[0;1];[1;0]] [3;1;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_220 : claim [true;true;false;true;true;true;false;false] 0 [] [] [] [].
Proof. exact (certify [true;true;false;true;true;true;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_221 : claim [true;true;false;true;true;true;false;true] 3 [5] [] [[]] [1].
Proof. exact (certify [true;true;false;true;true;true;false;true] 3 [5] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_222 : claim [true;true;false;true;true;true;true;false] 4 [1;4] [2] [[0];[1]] [3;0].
Proof. exact (certify [true;true;false;true;true;true;true;false] 4 [1;4] [2] [[0];[1]] [3;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_223 : claim [true;true;false;true;true;true;true;true] 0 [] [] [] [].
Proof. exact (certify [true;true;false;true;true;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_224 : claim [true;true;true;false;false;false;false;false] 0 [] [] [] [].
Proof. exact (certify [true;true;true;false;false;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_225 : claim [true;true;true;false;false;false;false;true] 4 [3;6;7] [1;2] [[0;0];[0;1];[1;0]] [0;3;2].
Proof. exact (certify [true;true;true;false;false;false;false;true] 4 [3;6;7] [1;2] [[0;0];[0;1];[1;0]] [0;3;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_226 : claim [true;true;true;false;false;false;true;false] 4 [2;7] [2] [[1];[0]] [1;2].
Proof. exact (certify [true;true;true;false;false;false;true;false] 4 [2;7] [2] [[1];[0]] [1;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_227 : claim [true;true;true;false;false;false;true;true] 2 [7] [] [[]] [2].
Proof. exact (certify [true;true;true;false;false;false;true;true] 2 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_228 : claim [true;true;true;false;false;true;false;false] 4 [2;6] [1] [[1];[0]] [1;3].
Proof. exact (certify [true;true;true;false;false;true;false;false] 4 [2;6] [1] [[1];[0]] [1;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_229 : claim [true;true;true;false;false;true;false;true] 2 [6] [] [[]] [3].
Proof. exact (certify [true;true;true;false;false;true;false;true] 2 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_230 : claim [true;true;true;false;false;true;true;false] 2 [2] [] [[]] [1].
Proof. exact (certify [true;true;true;false;false;true;true;false] 2 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_231 : claim [true;true;true;false;false;true;true;true] 4 [2;6;7] [1;2] [[1;1];[0;1];[1;0]] [1;3;2].
Proof. exact (certify [true;true;true;false;false;true;true;true] 4 [2;6;7] [1;2] [[1;1];[0;1];[1;0]] [1;3;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_232 : claim [true;true;true;false;true;false;false;false] 3 [3] [] [[]] [0].
Proof. exact (certify [true;true;true;false;true;false;false;false] 3 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_233 : claim [true;true;true;false;true;false;false;true] 2 [3] [] [[]] [0].
Proof. exact (certify [true;true;true;false;true;false;false;true] 2 [3] [] [[]] [0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_234 : claim [true;true;true;false;true;false;true;false] 0 [] [] [] [].
Proof. exact (certify [true;true;true;false;true;false;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_235 : claim [true;true;true;false;true;false;true;true] 4 [3;7] [1] [[0];[1]] [0;2].
Proof. exact (certify [true;true;true;false;true;false;true;true] 4 [3;7] [1] [[0];[1]] [0;2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_236 : claim [true;true;true;false;true;true;false;false] 0 [] [] [] [].
Proof. exact (certify [true;true;true;false;true;true;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_237 : claim [true;true;true;false;true;true;false;true] 4 [3;6] [2] [[0];[1]] [0;3].
Proof. exact (certify [true;true;true;false;true;true;false;true] 4 [3;6] [2] [[0];[1]] [0;3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_238 : claim [true;true;true;false;true;true;true;false] 3 [2] [] [[]] [1].
Proof. exact (certify [true;true;true;false;true;true;true;false] 3 [2] [] [[]] [1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_239 : claim [true;true;true;false;true;true;true;true] 0 [] [] [] [].
Proof. exact (certify [true;true;true;false;true;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_240 : claim [true;true;true;true;false;false;false;false] 0 [] [] [] [].
Proof. exact (certify [true;true;true;true;false;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_241 : claim [true;true;true;true;false;false;false;true] 0 [] [] [] [].
Proof. exact (certify [true;true;true;true;false;false;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_242 : claim [true;true;true;true;false;false;true;false] 0 [] [] [] [].
Proof. exact (certify [true;true;true;true;false;false;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_243 : claim [true;true;true;true;false;false;true;true] 3 [7] [] [[]] [2].
Proof. exact (certify [true;true;true;true;false;false;true;true] 3 [7] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_244 : claim [true;true;true;true;false;true;false;false] 0 [] [] [] [].
Proof. exact (certify [true;true;true;true;false;true;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_245 : claim [true;true;true;true;false;true;false;true] 3 [6] [] [[]] [3].
Proof. exact (certify [true;true;true;true;false;true;false;true] 3 [6] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_246 : claim [true;true;true;true;false;true;true;false] 4 [2;4] [4] [[0];[1]] [1;0].
Proof. exact (certify [true;true;true;true;false;true;true;false] 4 [2;4] [4] [[0];[1]] [1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_247 : claim [true;true;true;true;false;true;true;true] 0 [] [] [] [].
Proof. exact (certify [true;true;true;true;false;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_248 : claim [true;true;true;true;true;false;false;false] 0 [] [] [] [].
Proof. exact (certify [true;true;true;true;true;false;false;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_249 : claim [true;true;true;true;true;false;false;true] 4 [3;5] [4] [[0];[1]] [0;1].
Proof. exact (certify [true;true;true;true;true;false;false;true] 4 [3;5] [4] [[0];[1]] [0;1] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_250 : claim [true;true;true;true;true;false;true;false] 3 [1] [] [[]] [3].
Proof. exact (certify [true;true;true;true;true;false;true;false] 3 [1] [] [[]] [3] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_251 : claim [true;true;true;true;true;false;true;true] 0 [] [] [] [].
Proof. exact (certify [true;true;true;true;true;false;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_252 : claim [true;true;true;true;true;true;false;false] 3 [0] [] [[]] [2].
Proof. exact (certify [true;true;true;true;true;true;false;false] 3 [0] [] [[]] [2] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_253 : claim [true;true;true;true;true;true;false;true] 0 [] [] [] [].
Proof. exact (certify [true;true;true;true;true;true;false;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_254 : claim [true;true;true;true;true;true;true;false] 0 [] [] [] [].
Proof. exact (certify [true;true;true;true;true;true;true;false] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_255 : claim [true;true;true;true;true;true;true;true] 0 [] [] [] [].
Proof. exact (certify [true;true;true;true;true;true;true;true] 0 [] [] [] [] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
