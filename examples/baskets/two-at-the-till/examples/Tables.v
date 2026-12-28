From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames BlindTables CallSheet TwoAtTheTill.

Definition indexRows (k t:nat) : History :=
  filter (fun s=>assess (ladder k) s=?t) (history k).
Definition code (v:History) (i:nat) :=
  if forallb (visible i 0) v then 0 else if forallb (visible i 1) v then 1 else 2.
Definition mask (k:nat) (v:History) : Row :=
  match v with []=>[] | _=>map (code v) (ladder k) end.
Definition verdict (k t a b:nat) (oneOK twoOK:bool) (hist:History) :=
  Names k a b /\
  (oneOK=true <-> exists x,t=triangle k+x /\ OneOpen k x) /\
  (twoOK=true <-> exists x,t=triangle k+x /\ TwoOpen k x) /\
  hist=indexRows k t.

Definition exactCell (k t a b p q cnt:nat) (pattern:Row) (rows:History) :=
  Names k a b /\ p<=1 /\ q<=1 /\ NoDup rows /\ length rows=cnt /\ mask k rows=pattern /\
  forall s, In s rows <-> (In s (history k) /\ assess (ladder k) s=t /\
    visible a p s=true /\ visible b q s=true).

Lemma certify (k t a b:nat) (oneOK twoOK:bool) (h:History)
    (n:((0<?a) && (a<?b) && (b<=?k))=true)
    (x:Solo k t=oneOK) (y:Duo k t=twoOK)
    (e:indexRows k t=h) : verdict k t a b oneOK twoOK h.
Proof.
  rewrite !andb_true_iff,!Nat.ltb_lt,Nat.leb_le in n.
  assert (d:2<=k) by lia. subst oneOK. subst twoOK.
  destruct (buyer_law _ t d) as [p q].
  split;[unfold Names,both,ltN,leN,zero;lia|].
  split;[exact p|split;[exact q|symmetry;exact e]].
Qed.

Lemma receipt (k t a b p q cnt:nat) (pattern:Row) (rows h:History)
    (oneOK twoOK:bool) (ok:verdict k t a b oneOK twoOK h)
    (fp:((p<=?1) && (q<=?1))=true)
    (eq:filter (Mark a b p q) h=rows)
    (numberOK:length rows=cnt) (seen:mask k rows=pattern) :
    exactCell k t a b p q cnt pattern rows.
Proof.
  rewrite andb_true_iff,!Nat.leb_le in fp. destruct ok as [g [_ [_ u]]].
  split;[exact g|]. split;[exact (proj1 fp)|]. split;[exact (proj2 fp)|].
  split.
  - rewrite <-eq,u. apply NoDup_filter,NoDup_filter. exact (proj1 (list_law k)).
  - split;[exact numberOK|]. split;[exact seen|]. intro s.
    rewrite <-eq,u. unfold indexRows,Mark,andB.
    rewrite !filter_In,Nat.eqb_eq,andb_true_iff. tauto.
Qed.
Definition archive0 : History := [[0;0;1;1;1;1;0];[0;1;0;1;1;0;1];[0;1;1;0;0;1;1];[0;1;1;0;1;0;0];[1;0;0;1;0;1;1];[1;0;0;1;1;0;0];[1;0;1;0;0;1;0];[1;1;0;0;0;0;1]].
Theorem case_0 : verdict 7 42 6 7 true true archive0.
Proof. exact (certify 7 42 6 7 true true archive0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_0_0 : exactCell 7 42 6 7 0 0 1 [0;0;1;1;1;1;0] [[0;0;1;1;1;1;0]].
Proof. exact (receipt 7 42 6 7 0 0 1 [0;0;1;1;1;1;0] [[0;0;1;1;1;1;0]] archive0 true true case_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_0_1 : exactCell 7 42 6 7 1 0 3 [0;1;2;2;2;2;2] [[0;1;0;1;1;0;1];[0;1;1;0;0;1;1];[0;1;1;0;1;0;0]].
Proof. exact (receipt 7 42 6 7 1 0 3 [0;1;2;2;2;2;2] [[0;1;0;1;1;0;1];[0;1;1;0;0;1;1];[0;1;1;0;1;0;0]] archive0 true true case_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_0_2 : exactCell 7 42 6 7 0 1 3 [1;0;2;2;2;2;2] [[1;0;0;1;0;1;1];[1;0;0;1;1;0;0];[1;0;1;0;0;1;0]].
Proof. exact (receipt 7 42 6 7 0 1 3 [1;0;2;2;2;2;2] [[1;0;0;1;0;1;1];[1;0;0;1;1;0;0];[1;0;1;0;0;1;0]] archive0 true true case_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_0_3 : exactCell 7 42 6 7 1 1 1 [1;1;0;0;0;0;1] [[1;1;0;0;0;0;1]].
Proof. exact (receipt 7 42 6 7 1 1 1 [1;1;0;0;0;0;1] [[1;1;0;0;0;0;1]] archive0 true true case_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive1 : History := [[0;0;1;1;1;1;0];[0;1;0;1;1;0;1];[0;1;1;0;0;1;1];[0;1;1;0;1;0;0];[1;0;0;1;0;1;1];[1;0;0;1;1;0;0];[1;0;1;0;0;1;0];[1;1;0;0;0;0;1]].
Theorem case_1 : verdict 7 42 1 2 true true archive1.
Proof. exact (certify 7 42 1 2 true true archive1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_1_0 : exactCell 7 42 1 2 0 0 2 [2;2;2;2;1;0;0] [[0;1;1;0;1;0;0];[1;0;0;1;1;0;0]].
Proof. exact (receipt 7 42 1 2 0 0 2 [2;2;2;2;1;0;0] [[0;1;1;0;1;0;0];[1;0;0;1;1;0;0]] archive1 true true case_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_1_1 : exactCell 7 42 1 2 1 0 2 [2;1;0;2;2;0;1] [[0;1;0;1;1;0;1];[1;1;0;0;0;0;1]].
Proof. exact (receipt 7 42 1 2 1 0 2 [2;1;0;2;2;0;1] [[0;1;0;1;1;0;1];[1;1;0;0;0;0;1]] archive1 true true case_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_1_2 : exactCell 7 42 1 2 0 1 2 [2;0;1;2;2;1;0] [[0;0;1;1;1;1;0];[1;0;1;0;0;1;0]].
Proof. exact (receipt 7 42 1 2 0 1 2 [2;0;1;2;2;1;0] [[0;0;1;1;1;1;0];[1;0;1;0;0;1;0]] archive1 true true case_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_1_3 : exactCell 7 42 1 2 1 1 2 [2;2;2;2;0;1;1] [[0;1;1;0;0;1;1];[1;0;0;1;0;1;1]].
Proof. exact (receipt 7 42 1 2 1 1 2 [2;2;2;2;0;1;1] [[0;1;1;0;0;1;1];[1;0;0;1;0;1;1]] archive1 true true case_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive2 : History := [[0;0;1;1;1;0;1];[0;1;0;1;0;1;1];[0;1;0;1;1;0;0];[0;1;1;0;0;1;0];[1;0;0;0;1;1;1];[1;0;0;1;0;1;0];[1;0;1;0;0;0;1];[1;1;0;0;0;0;0]].
Theorem case_2 : verdict 7 41 5 7 true true archive2.
Proof. exact (certify 7 41 5 7 true true archive2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_2_0 : exactCell 7 41 5 7 0 0 2 [0;1;0;1;2;2;2] [[0;1;0;1;0;1;1];[0;1;0;1;1;0;0]].
Proof. exact (receipt 7 41 5 7 0 0 2 [0;1;0;1;2;2;2] [[0;1;0;1;0;1;1];[0;1;0;1;1;0;0]] archive2 true true case_2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_2_1 : exactCell 7 41 5 7 1 0 2 [0;2;1;2;2;2;2] [[0;0;1;1;1;0;1];[0;1;1;0;0;1;0]].
Proof. exact (receipt 7 41 5 7 1 0 2 [0;2;1;2;2;2;2] [[0;0;1;1;1;0;1];[0;1;1;0;0;1;0]] archive2 true true case_2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_2_2 : exactCell 7 41 5 7 0 1 3 [1;2;0;2;2;2;2] [[1;0;0;0;1;1;1];[1;0;0;1;0;1;0];[1;1;0;0;0;0;0]].
Proof. exact (receipt 7 41 5 7 0 1 3 [1;2;0;2;2;2;2] [[1;0;0;0;1;1;1];[1;0;0;1;0;1;0];[1;1;0;0;0;0;0]] archive2 true true case_2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_2_3 : exactCell 7 41 5 7 1 1 1 [1;0;1;0;0;0;1] [[1;0;1;0;0;0;1]].
Proof. exact (receipt 7 41 5 7 1 1 1 [1;0;1;0;0;0;1] [[1;0;1;0;0;0;1]] archive2 true true case_2 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive3 : History := [[0;0;1;1;1;1;1];[0;1;0;1;1;1;0];[0;1;1;0;1;0;1];[0;1;1;1;0;0;0];[1;0;0;1;1;0;1];[1;0;1;0;0;1;1];[1;0;1;0;1;0;0];[1;1;0;0;0;1;0]].
Theorem case_3 : verdict 7 43 4 6 true true archive3.
Proof. exact (certify 7 43 4 6 true true archive3 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_3_0 : exactCell 7 43 4 6 0 0 2 [1;0;1;0;2;2;2] [[1;0;1;0;0;1;1];[1;0;1;0;1;0;0]].
Proof. exact (receipt 7 43 4 6 0 0 2 [1;0;1;0;2;2;2] [[1;0;1;0;0;1;1];[1;0;1;0;1;0;0]] archive3 true true case_3 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_3_1 : exactCell 7 43 4 6 1 0 2 [2;0;2;1;1;2;1] [[0;0;1;1;1;1;1];[1;0;0;1;1;0;1]].
Proof. exact (receipt 7 43 4 6 1 0 2 [2;0;2;1;1;2;1] [[0;0;1;1;1;1;1];[1;0;0;1;1;0;1]] archive3 true true case_3 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_3_2 : exactCell 7 43 4 6 0 1 2 [2;1;2;0;2;2;2] [[0;1;1;0;1;0;1];[1;1;0;0;0;1;0]].
Proof. exact (receipt 7 43 4 6 0 1 2 [2;1;2;0;2;2;2] [[0;1;1;0;1;0;1];[1;1;0;0;0;1;0]] archive3 true true case_3 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_3_3 : exactCell 7 43 4 6 1 1 2 [0;1;2;1;2;2;0] [[0;1;0;1;1;1;0];[0;1;1;1;0;0;0]].
Proof. exact (receipt 7 43 4 6 1 1 2 [0;1;2;1;2;2;0] [[0;1;0;1;1;1;0];[0;1;1;1;0;0;0]] archive3 true true case_3 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive4 : History := [[0;0;1;1;0;1;1];[0;0;1;1;1;0;0];[0;1;0;0;1;1;1];[0;1;0;1;0;1;0];[0;1;1;0;0;0;1];[1;0;0;0;1;1;0];[1;0;0;1;0;0;1];[1;0;1;0;0;0;0]].
Theorem case_4 : verdict 7 40 6 7 true false archive4.
Proof. exact (certify 7 40 6 7 true false archive4 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_4_0 : exactCell 7 40 6 7 0 0 2 [0;0;1;1;2;2;2] [[0;0;1;1;0;1;1];[0;0;1;1;1;0;0]].
Proof. exact (receipt 7 40 6 7 0 0 2 [0;0;1;1;2;2;2] [[0;0;1;1;0;1;1];[0;0;1;1;1;0;0]] archive4 true false case_4 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_4_1 : exactCell 7 40 6 7 1 0 3 [0;1;2;2;2;2;2] [[0;1;0;0;1;1;1];[0;1;0;1;0;1;0];[0;1;1;0;0;0;1]].
Proof. exact (receipt 7 40 6 7 1 0 3 [0;1;2;2;2;2;2] [[0;1;0;0;1;1;1];[0;1;0;1;0;1;0];[0;1;1;0;0;0;1]] archive4 true false case_4 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_4_2 : exactCell 7 40 6 7 0 1 3 [1;0;2;2;2;2;2] [[1;0;0;0;1;1;0];[1;0;0;1;0;0;1];[1;0;1;0;0;0;0]].
Proof. exact (receipt 7 40 6 7 0 1 3 [1;0;2;2;2;2;2] [[1;0;0;0;1;1;0];[1;0;0;1;0;0;1];[1;0;1;0;0;0;0]] archive4 true false case_4 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_4_3 : exactCell 7 40 6 7 1 1 0 [] [].
Proof. exact (receipt 7 40 6 7 1 1 0 [] [] archive4 true false case_4 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive5 : History := [[0;1;0;1];[1;0;0;0]].
Theorem case_5 : verdict 4 14 2 4 false false archive5.
Proof. exact (certify 4 14 2 4 false false archive5 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_5_0 : exactCell 4 14 2 4 0 0 1 [0;1;0;1] [[0;1;0;1]].
Proof. exact (receipt 4 14 2 4 0 0 1 [0;1;0;1] [[0;1;0;1]] archive5 false false case_5 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_5_1 : exactCell 4 14 2 4 1 0 0 [] [].
Proof. exact (receipt 4 14 2 4 1 0 0 [] [] archive5 false false case_5 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_5_2 : exactCell 4 14 2 4 0 1 1 [1;0;0;0] [[1;0;0;0]].
Proof. exact (receipt 4 14 2 4 0 1 1 [1;0;0;0] [[1;0;0;0]] archive5 false false case_5 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_5_3 : exactCell 4 14 2 4 1 1 0 [] [].
Proof. exact (receipt 4 14 2 4 1 1 0 [] [] archive5 false false case_5 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive6 : History := [[0;1;1;0];[1;0;0;1]].
Theorem case_6 : verdict 4 15 2 4 true false archive6.
Proof. exact (certify 4 15 2 4 true false archive6 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_6_0 : exactCell 4 15 2 4 0 0 0 [] [].
Proof. exact (receipt 4 15 2 4 0 0 0 [] [] archive6 true false case_6 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_6_1 : exactCell 4 15 2 4 1 0 1 [0;1;1;0] [[0;1;1;0]].
Proof. exact (receipt 4 15 2 4 1 0 1 [0;1;1;0] [[0;1;1;0]] archive6 true false case_6 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_6_2 : exactCell 4 15 2 4 0 1 1 [1;0;0;1] [[1;0;0;1]].
Proof. exact (receipt 4 15 2 4 0 1 1 [1;0;0;1] [[1;0;0;1]] archive6 true false case_6 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_6_3 : exactCell 4 15 2 4 1 1 0 [] [].
Proof. exact (receipt 4 15 2 4 1 1 0 [] [] archive6 true false case_6 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive7 : History := [[0;1;1];[1;0;0]].
Theorem case_7 : verdict 3 9 1 3 true false archive7.
Proof. exact (certify 3 9 1 3 true false archive7 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_7_0 : exactCell 3 9 1 3 0 0 0 [] [].
Proof. exact (receipt 3 9 1 3 0 0 0 [] [] archive7 true false case_7 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_7_1 : exactCell 3 9 1 3 1 0 1 [0;1;1] [[0;1;1]].
Proof. exact (receipt 3 9 1 3 1 0 1 [0;1;1] [[0;1;1]] archive7 true false case_7 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_7_2 : exactCell 3 9 1 3 0 1 1 [1;0;0] [[1;0;0]].
Proof. exact (receipt 3 9 1 3 0 1 1 [1;0;0] [[1;0;0]] archive7 true false case_7 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_7_3 : exactCell 3 9 1 3 1 1 0 [] [].
Proof. exact (receipt 3 9 1 3 1 1 0 [] [] archive7 true false case_7 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive8 : History := [[0;1]].
Theorem case_8 : verdict 2 4 1 2 false false archive8.
Proof. exact (certify 2 4 1 2 false false archive8 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_8_0 : exactCell 2 4 1 2 0 0 0 [] [].
Proof. exact (receipt 2 4 1 2 0 0 0 [] [] archive8 false false case_8 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_8_1 : exactCell 2 4 1 2 1 0 1 [0;1] [[0;1]].
Proof. exact (receipt 2 4 1 2 1 0 1 [0;1] [[0;1]] archive8 false false case_8 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_8_2 : exactCell 2 4 1 2 0 1 0 [] [].
Proof. exact (receipt 2 4 1 2 0 1 0 [] [] archive8 false false case_8 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_8_3 : exactCell 2 4 1 2 1 1 0 [] [].
Proof. exact (receipt 2 4 1 2 1 1 0 [] [] archive8 false false case_8 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive9 : History := [[0;0;1;1;1;0;1;1];[0;0;1;1;1;1;0;0];[0;1;0;1;0;1;1;1];[0;1;0;1;1;0;1;0];[0;1;1;0;0;1;1;0];[0;1;1;0;1;0;0;1];[0;1;1;1;0;0;0;0];[1;0;0;0;1;1;1;1];[1;0;0;1;0;1;1;0];[1;0;0;1;1;0;0;1];[1;0;1;0;0;1;0;1];[1;0;1;0;1;0;0;0];[1;1;0;0;0;0;1;1];[1;1;0;0;0;1;0;0]].
Theorem case_9 : verdict 8 54 5 8 true true archive9.
Proof. exact (certify 8 54 5 8 true true archive9 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_9_0 : exactCell 8 54 5 8 0 0 2 [0;1;1;0;2;2;2;2] [[0;1;1;0;0;1;1;0];[0;1;1;0;1;0;0;1]].
Proof. exact (receipt 8 54 5 8 0 0 2 [0;1;1;0;2;2;2;2] [[0;1;1;0;0;1;1;0];[0;1;1;0;1;0;0;1]] archive9 true true case_9 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_9_1 : exactCell 8 54 5 8 1 0 5 [0;2;2;1;2;2;2;2] [[0;0;1;1;1;0;1;1];[0;0;1;1;1;1;0;0];[0;1;0;1;0;1;1;1];[0;1;0;1;1;0;1;0];[0;1;1;1;0;0;0;0]].
Proof. exact (receipt 8 54 5 8 1 0 5 [0;2;2;1;2;2;2;2] [[0;0;1;1;1;0;1;1];[0;0;1;1;1;1;0;0];[0;1;0;1;0;1;1;1];[0;1;0;1;1;0;1;0];[0;1;1;1;0;0;0;0]] archive9 true true case_9 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_9_2 : exactCell 8 54 5 8 0 1 5 [1;2;2;0;2;2;2;2] [[1;0;0;0;1;1;1;1];[1;0;1;0;0;1;0;1];[1;0;1;0;1;0;0;0];[1;1;0;0;0;0;1;1];[1;1;0;0;0;1;0;0]].
Proof. exact (receipt 8 54 5 8 0 1 5 [1;2;2;0;2;2;2;2] [[1;0;0;0;1;1;1;1];[1;0;1;0;0;1;0;1];[1;0;1;0;1;0;0;0];[1;1;0;0;0;0;1;1];[1;1;0;0;0;1;0;0]] archive9 true true case_9 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_9_3 : exactCell 8 54 5 8 1 1 2 [1;0;0;1;2;2;2;2] [[1;0;0;1;0;1;1;0];[1;0;0;1;1;0;0;1]].
Proof. exact (receipt 8 54 5 8 1 1 2 [1;0;0;1;2;2;2;2] [[1;0;0;1;0;1;1;0];[1;0;0;1;1;0;0;1]] archive9 true true case_9 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive10 : History := [].
Theorem case_10 : verdict 7 57 1 2 false false archive10.
Proof. exact (certify 7 57 1 2 false false archive10 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_10_0 : exactCell 7 57 1 2 0 0 0 [] [].
Proof. exact (receipt 7 57 1 2 0 0 0 [] [] archive10 false false case_10 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_10_1 : exactCell 7 57 1 2 1 0 0 [] [].
Proof. exact (receipt 7 57 1 2 1 0 0 [] [] archive10 false false case_10 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_10_2 : exactCell 7 57 1 2 0 1 0 [] [].
Proof. exact (receipt 7 57 1 2 0 1 0 [] [] archive10 false false case_10 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_10_3 : exactCell 7 57 1 2 1 1 0 [] [].
Proof. exact (receipt 7 57 1 2 1 1 0 [] [] archive10 false false case_10 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition archive11 : History := [[0;0;0;0;0;0;0]].
Theorem case_11 : verdict 7 28 1 6 false false archive11.
Proof. exact (certify 7 28 1 6 false false archive11 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_11_0 : exactCell 7 28 1 6 0 0 1 [0;0;0;0;0;0;0] [[0;0;0;0;0;0;0]].
Proof. exact (receipt 7 28 1 6 0 0 1 [0;0;0;0;0;0;0] [[0;0;0;0;0;0;0]] archive11 false false case_11 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_11_1 : exactCell 7 28 1 6 1 0 0 [] [].
Proof. exact (receipt 7 28 1 6 1 0 0 [] [] archive11 false false case_11 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_11_2 : exactCell 7 28 1 6 0 1 0 [] [].
Proof. exact (receipt 7 28 1 6 0 1 0 [] [] archive11 false false case_11 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_11_3 : exactCell 7 28 1 6 1 1 0 [] [].
Proof. exact (receipt 7 28 1 6 1 1 0 [] [] archive11 false false case_11 eq_refl eq_refl eq_refl eq_refl). Qed.
