From Stdlib Require Import Arith Lia Bool List.
Require Import Rack Retain Moves Capacity.
Import ListNotations.

Fixpoint checkAll (n:nat)(f:nat->bool):bool:=match n with
 | 0=>true | S k=>checkAll k f && f k end.
Lemma checked n f (ok:checkAll n f=true):forall x,x<n->f x=true.
Proof.
 induction n as [|n ih];[intros;lia|]. cbn [checkAll] in ok.
 apply andb_true_iff in ok. intros x hx. destruct(Nat.eq_dec x n);[subst;tauto|].
 apply ih;[tauto|lia].
Qed.
Definition on (xs:list nat):SetOf:=fun i=>existsb (Nat.eqb (S i)) xs.
Definition grid (masks:list nat):Hits:=fun i j=>Nat.eqb ((nth i masks 0/2^j)mod 2) 1.

(* Bit zero is Q=349, then 353, 357, 373. Printed IDs start at 1. *)
Definition meter:=grid [9;11;8;2;11;11;6;13;7;4;14;11;1;2;11;13;4;4;13;6;11].
Definition four:=on [2;8;9;11].
Definition six:=on [2;5;6;10;17;18].
Definition nine:=on [1;2;3;4;10;13;14;17;18].

Theorem legalGrid:proper 21 4 meter.
Proof.
 assert(c:checkAll 21(fun i=>Nat.leb 1(size 4 (holes meter i)))=true)by reflexivity.
 intros i hi. exact(proj1(Nat.leb_le _ _) (checked _ _ c i hi)).
Qed.

Theorem hitsEach a (ok:checkAll 4(fun j=>Nat.eqb(count 21 meter a j)3)=true):
 safe 21 4 meter (uniformNeed 3) a /\ tight 21 4 meter (uniformNeed 3) a.
Proof.
 assert(every:forall j,j<4->count 21 meter a j=3).
 { intros j hj. exact(proj1(Nat.eqb_eq _ _)(checked _ _ ok j hj)). }
 split;[intros j hj;rewrite every by assumption;reflexivity|].
 assert(hit:checkAll 21(fun i=>meter i 0||meter i 1||meter i 2||meter i 3)=true)by reflexivity.
 intros x hx _. pose proof(checked _ _ hit x hx)as row.
 rewrite !orb_true_iff in row. destruct row as [[[h|h]|h]|h].
 - exists 0. split;[lia|]. split;[exact h|apply every;lia].
 - exists 1. split;[lia|]. split;[exact h|apply every;lia].
 - exists 2. split;[lia|]. split;[exact h|apply every;lia].
 - exists 3. split;[lia|]. split;[exact h|apply every;lia].
Qed.
Theorem best:shortest 21 4 meter (uniformNeed 3) four /\ uniform 21 4 meter four.
Proof.
 exact(full 21 4 meter 1 four legalGrid ltac:(lia)
       (proj1(hitsEach four eq_refl)) eq_refl).
Qed.

Theorem examples:
 (safe 21 4 meter (uniformNeed 3) six /\ tight 21 4 meter (uniformNeed 3) six) /\
 (safe 21 4 meter (uniformNeed 3) nine /\ tight 21 4 meter (uniformNeed 3) nine) /\
 size 21 four=4 /\ size 21 six=6 /\ size 21 nine=9 /\
 fresh 21 six four=3 /\ fresh 21 nine four=3.
Proof. split;[apply hitsEach;reflexivity|]. split;[apply hitsEach;reflexivity|]. repeat split. Qed.

Theorem bothPaths:
 route 21 4 meter (uniformNeed 3) true 3 six four /\
 route 21 4 meter (uniformNeed 3) true 3 nine four.
Proof.
 assert(two:forall a,safe 21 4 meter (uniformNeed 3) a->fresh 21 a four=3->
   route 21 4 meter (uniformNeed 3) true 3 a four).
 { intros a ok len. destruct best as [[g opt] thin].
   exact(travel _ _ _ _ true _ _ _ ok g (opt _ ok) (fun i hi v _ => thin i hi v) (fun _=>best) len). }
 split;apply two;try reflexivity;apply hitsEach;reflexivity.
Qed.

Definition cross:=grid [3;12;48;21;42].
Definition old:=on [1;2;3].
Definition new:=on [4;5].
Theorem crossGood:safe 5 6 cross (uniformNeed 1) old /\ safe 5 6 cross (uniformNeed 1) new /\
 size 5 new<size 5 old.
Proof.
 assert(v:forall a, checkAll 6(fun j=>Nat.leb 1(count 5 cross a j))=true ->
   safe 5 6 cross (uniformNeed 1) a).
 { intros a ok j hj. exact(proj1(Nat.leb_le _ _)(checked _ _ ok j hj)). }
 split;[apply v;reflexivity|]. split;[apply v;reflexivity|]. vm_compute;lia.
Qed.
Theorem blocked:~exists b,hop 5 old b /\ safe 5 6 cross (uniformNeed 1) b.
Proof.
 intros [b [[len [x [hx [ax [bx under]]]]] ok]].
 assert(item:(b 3=true /\ b 4=false) \/ (b 3=false /\ b 4=true)).
 { assert(x=3 \/ x=4).
   { destruct x as [|[|[|[|[|x]]]]];try discriminate;lia. }
   destruct H as [-> | ->].
   - left. split;[exact bx|]. destruct(b 4)eqn:e;[|reflexivity].
     pose proof(under 4 ltac:(lia) e). discriminate.
   - right. split;[|exact bx]. destruct(b 3)eqn:e;[|reflexivity].
     pose proof(under 3 ltac:(lia) e). discriminate. }
 pose proof(ok 0 ltac:(lia))as h0. pose proof(ok 1 ltac:(lia))as h1.
 pose proof(ok 2 ltac:(lia))as h2. pose proof(ok 3 ltac:(lia))as h3.
 pose proof(ok 4 ltac:(lia))as h4. pose proof(ok 5 ltac:(lia))as h5.
 cbv delta [count supporters size] beta iota in len,h0,h1,h2,h3,h4,h5.
 destruct item as [[u v]|[u v]]; rewrite u,v in len,h0,h1,h2,h3,h4,h5;
   destruct (b 0),(b 1),(b 2);vm_compute in len,h0,h1,h2,h3,h4,h5;lia.
Qed.
