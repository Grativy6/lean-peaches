From Stdlib Require Import Arith Bool Lia List.
Require Import Fault Panels.
Import ListNotations.

Fixpoint apart (g:Panel) x y (qs:list nat) :=
 match qs with
 | []=>0
 | i::tail=>diff (g i x) (g i y)+apart g x y tail
 end.
Definition Static (g:Panel) (f:Label) (D:nat->Prop) d n :=
 exists qs:list nat,length qs<=n /\ forall x y,D x->D y->f x<>f y->d<=apart g x y qs.

Lemma smallCharge (row:bool) qs :
    apart lamp 5 7 qs+apart lamp 9 13 qs+apart lamp 5 13 qs+
      (if row then apart lamp 7 23 qs else apart lamp 11 90 qs)<=length qs.
Proof.
 induction qs as [|i tail ih]; [destruct row;auto|].
 assert (cost: diff (lamp i 5) (lamp i 7) + diff (lamp i 9) (lamp i 13) +
       diff (lamp i 5) (lamp i 13) +
       (if row then diff (lamp i 7) (lamp i 23) else diff (lamp i 11) (lamp i 90)) <= 1).
 { destruct row;destruct i as [|[|[|[|[|[|[|i]]]]]]];vm_compute;lia. }
 destruct row;cbn [apart length];lia.
Qed.

Lemma smallRepeat d :
 exists qs:list nat,length qs=4*d /\ forall x y,ten x->ten y->x<>y->d<=apart lamp x y qs.
Proof.
 induction d as [|d ih].
 - exists []. split;auto;intros;lia.
 - destruct ih as [qs [len ih]]. exists (1::2::3::4::qs). split;[cbn [length];lia|].
   intros x y l r ne. specialize (ih x y l r ne).
   cbn [apart]. unfold diff.
   destruct (eqb (lamp 1 x) (lamp 1 y)) eqn:a;try lia.
   destruct (eqb (lamp 2 x) (lamp 2 y)) eqn:b;try lia.
   destruct (eqb (lamp 3 x) (lamp 3 y)) eqn:c;try lia.
   destruct (eqb (lamp 4 x) (lamp 4 y)) eqn:h;try lia.
   apply eqb_prop in a,b,c,h. exfalso. exact (ne (distinct _ _ l r a b c h)).
Qed.

Lemma fixed r d n : Static lamp (target r) ten d n <-> 4*d<=n.
Proof.
 split.
 - intros [qs [len u]]. pose proof (smallCharge r qs).
   pose proof (u 5 7 ltac:(unfold ten;tauto) ltac:(unfold ten;tauto)
     ltac:(destruct r;vm_compute;congruence)).
   pose proof (u 9 13 ltac:(unfold ten;tauto) ltac:(unfold ten;tauto)
     ltac:(destruct r;vm_compute;congruence)).
   pose proof (u 5 13 ltac:(unfold ten;tauto) ltac:(unfold ten;tauto)
     ltac:(destruct r;vm_compute;congruence)).
   destruct r.
   + pose proof (u 7 23 ltac:(unfold ten;tauto) ltac:(unfold ten;tauto)
      ltac:(vm_compute;congruence)). lia.
   + pose proof (u 11 90 ltac:(unfold ten;tauto) ltac:(unfold ten;tauto)
      ltac:(vm_compute;congruence)). lia.
 - intro l. destruct (smallRepeat d) as [qs [len u]].
   exists qs. split;[lia|]. intros x y a b c. apply u;congruence.
Qed.

Lemma blockCharge qs : apart block 0 1 qs+apart block 2 3 qs<=length qs.
Proof.
 induction qs as [|i tail ih];[auto|].
 assert (cost:diff (block i 0) (block i 1) + diff (block i 2) (block i 3)<=1).
 { destruct i as [|[|[|i]]];vm_compute;lia. }
 cbn [apart length];lia.
Qed.
Lemma blockRepeat d :
 exists qs:list nat,length qs=2*d /\ forall x y,four x->four y->full x<>full y->d<=apart block x y qs.
Proof.
 induction d as [|d ih].
 - exists []. split;auto;intros;lia.
 - destruct ih as [qs [len ih]]. exists (0::2::qs). split;[cbn [length];lia|].
   intros x y l r ne. specialize (ih x y l r ne).
   cbn [apart]. unfold diff.
   destruct (eqb (block 0 x) (block 0 y)) eqn:a;try lia.
   destruct (eqb (block 2 x) (block 2 y)) eqn:b;try lia.
   apply eqb_prop in a,b. exfalso. revert a b ne.
   destruct l as [->|[->|[->| ->]]];destruct r as [->|[->|[->| ->]]];vm_compute;congruence.
Qed.

Lemma fixedFour d n : Static block full four d n <-> 2*d<=n.
Proof.
 split.
 - intros [qs [len u]]. pose proof (blockCharge qs).
   pose proof (u 0 1 ltac:(unfold four;tauto) ltac:(unfold four;tauto) ltac:(vm_compute;congruence)).
   pose proof (u 2 3 ltac:(unfold four;tauto) ltac:(unfold four;tauto) ltac:(vm_compute;congruence)). lia.
 - intro l. destruct (blockRepeat d) as [qs [len u]]. exists qs. split;auto;lia.
Qed.
