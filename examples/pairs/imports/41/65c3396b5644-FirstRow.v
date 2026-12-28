From Stdlib Require Import Arith Lia.
Require Import GrowingLists Fork820.
Require Import BeforeRow2 BeforeRow84 BeforeRow166 BeforeRow248 BeforeRow330
  BeforeRow412 BeforeRow494 BeforeRow576 BeforeRow658 BeforeRow740.

Theorem earlier n (lo:2<=n) (hi:n<820) : chain n.
Proof.
  destruct (lt_dec n 84) as [yes|b0];[apply through2;lia|].
  destruct (lt_dec n 166) as [yes|b1];[apply through84;lia|].
  destruct (lt_dec n 248) as [yes|b2];[apply through166;lia|].
  destruct (lt_dec n 330) as [yes|b3];[apply through248;lia|].
  destruct (lt_dec n 412) as [yes|b4];[apply through330;lia|].
  destruct (lt_dec n 494) as [yes|b5];[apply through412;lia|].
  destruct (lt_dec n 576) as [yes|b6];[apply through494;lia|].
  destruct (lt_dec n 658) as [yes|b7];[apply through576;lia|].
  destruct (lt_dec n 740) as [yes|b8];[apply through658;lia|].
  apply through740;lia.
Qed.
Theorem first :
    (2<=820 /\ ~chain 820) /\ forall n,2<=n -> ~chain n -> 820<=n.
Proof.
  split;[split;[lia|exact lost]|].
  intros n h bad. destruct (le_dec 820 n);[easy|exfalso;apply bad,earlier;lia].
Qed.
Print Assumptions first.
