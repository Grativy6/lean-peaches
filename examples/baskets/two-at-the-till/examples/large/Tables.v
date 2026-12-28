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
Definition archive0 : History := [[0;0;1;1;1;0;1;1];[0;0;1;1;1;1;0;0];[0;1;0;1;0;1;1;1];[0;1;0;1;1;0;1;0];[0;1;1;0;0;1;1;0];[0;1;1;0;1;0;0;1];[0;1;1;1;0;0;0;0];[1;0;0;0;1;1;1;1];[1;0;0;1;0;1;1;0];[1;0;0;1;1;0;0;1];[1;0;1;0;0;1;0;1];[1;0;1;0;1;0;0;0];[1;1;0;0;0;0;1;1];[1;1;0;0;0;1;0;0]].
Theorem case_0 : verdict 8 54 5 8 true true archive0.
Proof. exact (certify 8 54 5 8 true true archive0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_0_0 : exactCell 8 54 5 8 0 0 2 [0;1;1;0;2;2;2;2] [[0;1;1;0;0;1;1;0];[0;1;1;0;1;0;0;1]].
Proof. exact (receipt 8 54 5 8 0 0 2 [0;1;1;0;2;2;2;2] [[0;1;1;0;0;1;1;0];[0;1;1;0;1;0;0;1]] archive0 true true case_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_0_1 : exactCell 8 54 5 8 1 0 5 [0;2;2;1;2;2;2;2] [[0;0;1;1;1;0;1;1];[0;0;1;1;1;1;0;0];[0;1;0;1;0;1;1;1];[0;1;0;1;1;0;1;0];[0;1;1;1;0;0;0;0]].
Proof. exact (receipt 8 54 5 8 1 0 5 [0;2;2;1;2;2;2;2] [[0;0;1;1;1;0;1;1];[0;0;1;1;1;1;0;0];[0;1;0;1;0;1;1;1];[0;1;0;1;1;0;1;0];[0;1;1;1;0;0;0;0]] archive0 true true case_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_0_2 : exactCell 8 54 5 8 0 1 5 [1;2;2;0;2;2;2;2] [[1;0;0;0;1;1;1;1];[1;0;1;0;0;1;0;1];[1;0;1;0;1;0;0;0];[1;1;0;0;0;0;1;1];[1;1;0;0;0;1;0;0]].
Proof. exact (receipt 8 54 5 8 0 1 5 [1;2;2;0;2;2;2;2] [[1;0;0;0;1;1;1;1];[1;0;1;0;0;1;0;1];[1;0;1;0;1;0;0;0];[1;1;0;0;0;0;1;1];[1;1;0;0;0;1;0;0]] archive0 true true case_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem cell_0_3 : exactCell 8 54 5 8 1 1 2 [1;0;0;1;2;2;2;2] [[1;0;0;1;0;1;1;0];[1;0;0;1;1;0;0;1]].
Proof. exact (receipt 8 54 5 8 1 1 2 [1;0;0;1;2;2;2;2] [[1;0;0;1;0;1;1;0];[1;0;0;1;1;0;0;1]] archive0 true true case_0 eq_refl eq_refl eq_refl eq_refl). Qed.
