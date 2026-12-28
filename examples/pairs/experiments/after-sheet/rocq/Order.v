From Stdlib Require Import Arith List Bool Lia.
Import ListNotations.
Require Import Phone Signal Desk.
Definition Ranks:=(nat->nat)%type.
Definition Need:=(nat*list nat)%type.
Definition conditions : list Need := [(3,[1]);(3,[2]);(3,[1;2]);(3,[6]);(4,[0]);(4,[1]);(4,[2]);(4,[3]);(4,[6]);(4,[1;6]);(4,[3;6]);(5,[1]);(5,[3]);(5,[4]);(5,[6]);(6,[1])].
Definition satisfied(r:Ranks)(k:Need):=exists i,In i (snd k) /\ r i<r (fst k).
Definition usable r:=forall k,In k conditions->satisfied r k.
Definition six(r:Ranks):=r 1<r 6 /\ r 2<r 3 /\ r 6<r 3 /\ r 3<r 4 /\ r 0<r 4 /\ r 4<r 5.
Definition parallel:Ranks:=fun i=>if i=?6 then 1 else if i<?3 then 0 else i-1.
Definition standard:Ranks:=fun i=>i.
Definition readLast:Ranks:=fun i=>if i=?6 then 3 else if i<?3 then i else i+1.
Definition quicker m:=exists r,usable r /\ forall i,i<7->r i<m.
Lemma single r x y (u:usable r)(g:In (x,[y]) conditions):r y<r x.
Proof. destruct(u _ g)as [i [m e]];cbn [snd In] in m;destruct m as [-> |[]];exact e. Qed.
Theorem orderTest r:usable r<->six r.
Proof.
 split.
 - intro u;unfold six;repeat split;apply single;try assumption;unfold conditions;cbn [In];tauto.
 - unfold six;intros h k g. cbn [conditions In] in g.
   repeat destruct g as [<- |g];try contradiction;unfold satisfied;cbn [fst snd];
      match goal with | |- exists i,In i (?x::_) /\ _=>exists x end;split;try now left.
   all:lia.
Qed.
Theorem failChronological:~usable standard.
Proof. intro h;apply orderTest in h;unfold six,standard in h;lia. Qed.
Theorem succeeds:usable readLast.
Proof. apply orderTest;unfold six,readLast;cbn;lia. Qed.
Theorem batchPrice m:quicker m<->5<=m.
Proof.
 split.
 - intros [r [h g]]. apply orderTest in h. unfold six in h;specialize(g 5 ltac:(lia));lia.
 - intro h. exists parallel;split.
   + apply orderTest;unfold six,parallel;cbn;lia.
   + intros i t;unfold parallel. destruct (Nat.eqb_spec i 6),(Nat.ltb_spec i 3);lia.
Qed.
