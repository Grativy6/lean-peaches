From Stdlib Require Import Arith ZArith Lia List Permutation.
Require Import Twins Prices Inventory Feeds.
Import ListNotations.
Open Scope Z_scope.

Definition high d:=d-d/2.
Definition toll d h:=Z.to_nat (Z.max (high d)(high h)).
Definition fill d h w:=high d-h/2+w.
Definition bank d h:=pool(toll d h-1)%nat.
Definition extra d h w:=rest(toll d h-1)%nat(fill d h w).
Definition original d h w:=row(d/2)(high d)(fill d h w)(high h)(h/2)(extra d h w).
Definition revised d h w:=turned(d/2)(high d)(fill d h w)(high h)(h/2)(extra d h w).
Definition stock d h:Row:=1::(d/2)::(-high d)::(-high h)::(h/2)::bank d h.
Definition start d h w:=book(toll d h)(original d h w).
Definition finish d h w:=edit(start d h w)1%nat 4%nat.
Definition old d h w:=net(toll d h)(start d h w).
Definition new d h w:=net(toll d h)(finish d h w).

Lemma halves (d:Z):2*(d/2)<=d<=2*(d/2)+1.
Proof.
 pose proof(Z.div_mod d 2 ltac:(lia)).
 pose proof(Z.mod_pos_bound d 2 ltac:(lia));lia.
Qed.
Lemma member d h w(ld:2<=d)(lh:2<=h)(ok:within d h w):In(fill d h w)(bank d h).
Proof.
 pose proof(halves d). pose proof(halves h).
 apply allowed. unfold fill,toll,high,within in *;lia.
Qed.

Theorem inventory d h w (ld:2<=d)(lh:2<=h)(ok:within d h w):
 Permutation(gross(toll d h)(original d h w))(gross(toll d h)(stock d h))/\
 Permutation(gross(toll d h)(revised d h w))(gross(toll d h)(stock d h)).
Proof.
 assert(ret:Permutation(fill d h w::extra d h w)(bank d h)).
 { exact(proj2(proj2(remainder _ _ (member _ _ _ ld lh ok)))). }
 assert(same:Permutation(original d h w)(stock d h)).
 { unfold original,row,stock. apply perm_skip,perm_skip,perm_skip.
   change(Permutation(fill d h w::([-high h;h/2]++extra d h w))([-high h;h/2]++bank d h)).
   eapply Permutation_trans;[apply Permutation_middle|].
   apply Permutation_app_head;exact ret. }
 split;apply Permutation_map;[exact same|].
 apply Permutation_trans with(original d h w);[apply editsStock|exact same].
Qed.
Theorem actual d h w t:finish d h w t=book(toll d h)(revised d h w)t.
Proof. apply twoEdits. Qed.

Theorem feasible d h w (ld:2<=d)(lh:2<=h)(ok:within d h w):
 Valid(start d h w)/\Valid(finish d h w).
Proof.
 apply validBoth.
 assert(bounds:forall z,In z(bank d h)-> -Z.of_nat(toll d h)<=z).
 { intros z m;apply allowed in m;lia. }
 pose proof(bounds _ (member _ _ _ ld lh ok))as low.
 pose proof(halves d);pose proof(halves h).
 intros y hit. cbn[row In]in hit.
 destruct hit as[<-|[<-|[<-|[<-|[<-|[<-|last]]]]]];try(unfold toll,high,fill in *;lia).
 apply bounds;exact(keep _ _ _ last).
Qed.

Theorem scores d h w:
 old d h w 0%nat=0 /\ old d h w 1%nat=1 /\ old d h w 2%nat=1+d/2 /\
 old d h w 3%nat=1+d/2-high d /\ old d h w 4%nat=1+d/2+w-h/2 /\
 old d h w 5%nat=1+d/2+w-h /\ new d h w 2%nat=1-high d /\ new d h w 5%nat=1+d/2+w.
Proof.
 unfold new,old,net. rewrite !actual.
 unfold start,original,revised,row,turned,book,gross.
 cbn[map firstn sum]. unfold fill,high;lia.
Qed.
Theorem tailScore d h w t:
 old d h w (6+t)%nat=1+d/2+w-high h+value(toll d h)(extra d h w)t.
Proof.
 change(value(toll d h)(row(d/2)(high d)(fill d h w)(high h)(h/2)(extra d h w))
   (S(S(S(S(S(S t))))))=1+d/2+w-high h+value(toll d h)(extra d h w)t).
 unfold row;rewrite !next. unfold fill,high;lia.
Qed.
Theorem exactLog d h w:log(old d h w)(new d h w)1%nat 4%nat d h.
Proof.
 pose proof(completeLog (toll d h)(start d h w)1%nat 4%nat ltac:(unfold apart;lia))as obs.
 pose proof(scores d h w)as table.
 assert(p:dropAt(old d h w)(new d h w)1%nat=d).
 { change(old d h w 2%nat-new d h w 2%nat=d);unfold high in table;lia. }
 assert(q:dropAt(new d h w)(old d h w)4%nat=h).
 { change(new d h w 5%nat-old d h w 5%nat=h);lia. }
 change(log(old d h w)(new d h w)1%nat 4%nat
    (dropAt(old d h w)(new d h w)1%nat)(dropAt(new d h w)(old d h w)4%nat))in obs.
 now rewrite p,q in obs.
Qed.
