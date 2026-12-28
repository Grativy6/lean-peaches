From Stdlib Require Import List NArith Bool PeanoNat Lia Permutation.
Import ListNotations.
Open Scope nat_scope.

Require Import WireFrame FindPins Original.
Definition sample:list N:=[1547;659;1299;1187;1301]%N.
Definition wrong:Seq:=[1;3;2;0;4].
Definition c:=signatures sample.
Definition valid (p:Seq):=perm (map (rowcode p) c) c.
Definition together (s:Seq):=length (filter (fun x=>forallb (fun i=>bit x i=?1) s) c).

Theorem sample_law: Indexed sample.
Proof. split;[apply roster_check|apply fit_check];vm_compute;repeat split. Qed.
Theorem check_law:filter valid (orders 5 (seq 0 5)) =
    [[0;1;2;3;4];[3;1;2;0;4]].
Proof. vm_compute. reflexivity. Qed.
Theorem exact_law (p:Seq)(r:Permutation p (seq 0 5)):
   Permutation (map (rowcode p) c) c <-> p=[0;1;2;3;4] \/ p=[3;1;2;0;4].
Proof.
 pose proof (enumerates_orders _ _ r) as t. rewrite (Permutation_length r),length_seq in t.
 pose proof (filter_In valid p (orders 5 (seq 0 5))) as m.
 rewrite check_law in m. unfold valid in m. rewrite perm_law in m. cbn [In] in m.
 split.
 - intro h. destruct (proj2 m (conj t h)) as [u|[u|[]]];auto.
 - intros [e|e]; apply (proj2 (proj1 m (ltac:(auto)))).
Qed.
Theorem omitted_law :
  together [0;2;3]=3 /\ together (map (fun i=>nth i wrong 5) [0;2;3])=2 /\
  In 8 c /\ rowcode wrong 8=2 /\ ~In 2 c /\ valid wrong=false.
Proof. rewrite <-present,<-present. vm_compute. repeat split. discriminate. Qed.
