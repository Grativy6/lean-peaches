From Stdlib Require Import Arith Lia Bool List.
Require Import Walk.

Definition zig k i:Path:=fun j=>
 if j mod 2=?0 then i+j/2
 else if j/2<?i then i-1-j/2 else 2*k+i-1-j/2.
Definition loop k i:Path:=fun j=>
 if j=?2*k then i else if j+1=?2*k then 2*k else zig k i(j+1).
Definition seam k:Path:=fun j=>if j=?0 then 2*k-1 else j-1.

Lemma parity x:x=2*(x/2)+x mod 2 /\ x mod 2<2.
Proof. split;[apply Nat.div_mod|apply Nat.mod_upper_bound];lia. Qed.
Theorem zigFit k i (hi:i<k):simple (2*k)(2*k-1)(zig k i).
Proof.
 split.
 - intros j hj. pose proof(parity j). unfold zig.
   destruct(Nat.eqb_spec(j mod 2)0),(Nat.ltb_spec0(j/2)i);lia.
 - intros a b lt hb. pose proof(parity a). pose proof(parity b). unfold zig.
   destruct(Nat.eqb_spec(a mod 2)0),(Nat.ltb_spec0(a/2)i),
     (Nat.eqb_spec(b mod 2)0),(Nat.ltb_spec0(b/2)i);lia.
Qed.
Lemma endpoints k i (hi:i<k):
 zig k i 0=i /\ zig k i 1=seam k i /\ zig k i (2*k-1)=k+i.
Proof.
 unfold zig,seam. split;[cbn;lia|]. split.
 - replace (1 mod 2)with 1 by reflexivity. replace (1/2)with 0 by reflexivity.
   destruct(Nat.eqb_spec i 0),(Nat.ltb_spec0 0 i);cbn [Nat.eqb];lia.
 - pose proof(parity(2*k-1)).
   destruct(Nat.eqb_spec((2*k-1)mod 2)0),(Nat.ltb_spec0((2*k-1)/2)i);lia.
Qed.
Theorem loopFit k i (hi:i<k):simple (2*k+1)(2*k)(loop k i).
Proof.
 destruct(zigFit _ _ hi)as [bound diff]. pose proof(proj1(endpoints _ _ hi))as first.
 split.
 - intros j hj. unfold loop.
   destruct(Nat.eqb_spec j(2*k)),(Nat.eqb_spec(j+1)(2*k));try lia.
   specialize(bound (j+1)ltac:(lia)). lia.
 - intros a b lt hb. unfold loop.
   destruct(Nat.eqb_spec a(2*k));[lia|].
   destruct(Nat.eqb_spec b(2*k)).
   + destruct(Nat.eqb_spec(a+1)(2*k));[lia|].
     specialize(diff 0(a+1)ltac:(lia)ltac:(lia)). lia.
   + destruct(Nat.eqb_spec(a+1)(2*k));[lia|].
     destruct(Nat.eqb_spec(b+1)(2*k));[specialize(bound (a+1)ltac:(lia));lia|apply diff;lia].
Qed.
Theorem seamFit k (pos:0<k):simple (2*k+1)k(seam k).
Proof.
 unfold seam. split.
 - intros j hj. destruct(Nat.eqb_spec j 0);lia.
 - intros a b lt hb. destruct(Nat.eqb_spec a 0),(Nat.eqb_spec b 0);lia.
Qed.
Definition adjacent m u v (f:Path):=
 exists j,j<m /\ ((f j=u /\ f(j+1)=v) \/ (f j=v /\ f(j+1)=u)).

Lemma up k i t:zig k i(2*t)=i+t.
Proof.
 unfold zig. pose proof(parity(2*t)).
 destruct(Nat.eqb_spec((2*t)mod 2)0);lia.
Qed.
Lemma down k i t:zig k i(2*t+1)=if t<?i then i-1-t else 2*k+i-1-t.
Proof.
 unfold zig. pose proof(parity(2*t+1)).
 destruct(Nat.eqb_spec((2*t+1)mod 2)0);[lia|].
 replace((2*t+1)/2)with t by lia. reflexivity.
Qed.
Lemma zstep k i t:zig k i(2*t+1+1)=i+(t+1).
Proof. replace(2*t+1+1)with(2*(t+1))by lia. apply up. Qed.

Lemma leftHalf k i u v (a:i<k)(lt:u<v)
 (mid:u+v=2*i \/ u+v+1=2*i):adjacent(2*k-1)u v(zig k i).
Proof.
 set(t:=i-u-1).
 assert(s:t<i)by(unfold t;lia).
 assert(minus:zig k i(2*t+1)=u).
 { rewrite down. destruct(Nat.ltb_spec0 t i);unfold t in *;lia. }
 destruct mid.
 - exists(2*t+1). split;[lia|]. left. split;[exact minus|].
   rewrite zstep. unfold t. lia.
 - exists(2*t). split;[lia|]. right. split;[rewrite up;unfold t;lia|exact minus].
Qed.

Lemma rightHalf k i u v (a:i<k)(lt:u<v)(hi:v<2*k)
 (mid:u+v=2*(k+i) \/ u+v+1=2*(k+i)):adjacent(2*k-1)u v(zig k i).
Proof.
 set(t:=2*k+i-1-v).
 assert(s:i<=t)by(unfold t;lia).
 assert(minus:zig k i(2*t+1)=v).
 { rewrite down. destruct(Nat.ltb_spec0 t i);unfold t in *;lia. }
 destruct mid.
 - exists(2*t+1). split;[unfold t;lia|]. right. split;[exact minus|].
   rewrite zstep. unfold t. lia.
 - exists(2*t). split;[unfold t;lia|]. left. split;[rewrite up;unfold t;lia|exact minus].
Qed.

Theorem locate k u v (lt:u<v)(hi:v<2*k):
 exists i,i<k /\ adjacent (2*k-1) u v (zig k i).
Proof.
 destruct(parity(u+v+1))as [a b].
 destruct(lt_dec ((u+v+1)/2)k)as [low|high].
 - exists((u+v+1)/2). split;[assumption|]. apply leftHalf;lia.
 - exists((u+v+1)/2-k). split;[lia|]. apply rightHalf;lia.
Qed.
Theorem shift k i (hi:i<k) j (hj:j<2*k-1):
 adjacent k(zig k i j)(zig k i (j+1))(seam k) \/
 adjacent (2*k)(zig k i j)(zig k i(j+1))(loop k i).
Proof.
 destruct(Nat.eq_dec j 0)as [->|ne].
 - left. exists i. split;[assumption|]. right. split.
   + symmetry;exact(proj1(proj2(endpoints _ _ hi))).
   + rewrite (proj1(endpoints _ _ hi)). unfold seam.
     destruct(Nat.eqb_spec(i+1)0);lia.
 - right. exists(j-1). split;[lia|]. left. unfold loop.
   replace (j-1+1)with j by lia.
   destruct(Nat.eqb_spec(j-1)(2*k)),(Nat.eqb_spec j(2*k)),(Nat.eqb_spec(j+1)(2*k));lia.
Qed.
Theorem spoke k i (hi:i<k):
 adjacent (2*k)i (2*k)(loop k i) /\ adjacent (2*k)(k+i)(2*k)(loop k i).
Proof.
 assert(e:loop k i(2*k-1)=2*k).
 { unfold loop. destruct(Nat.eqb_spec(2*k-1)(2*k)),(Nat.eqb_spec(2*k-1+1)(2*k));lia. }
 split.
 - exists(2*k-1). split;[lia|]. right. split;[exact e|].
   replace(2*k-1+1)with (2*k)by lia. unfold loop. now rewrite Nat.eqb_refl.
 - exists(2*k-2). split;[lia|]. left. replace(2*k-2+1)with(2*k-1)by lia.
   split;[|exact e]. unfold loop. replace(2*k-2+1)with(2*k-1)by lia.
   destruct(Nat.eqb_spec(2*k-2)(2*k)),(Nat.eqb_spec(2*k-1)(2*k));try lia.
   exact(proj2(proj2(endpoints _ _ hi))).
Qed.
Theorem oddLocate k u v (lt:u<v)(hi:v<2*k+1):
 adjacent k u v(seam k) \/ exists i,i<k /\ adjacent (2*k)u v(loop k i).
Proof.
 destruct(Nat.eq_dec v(2*k))as [->|ne].
 - right. destruct(lt_dec u k)as [a|b].
   + exists u. split;[assumption|exact(proj1(spoke _ _ a))].
   + assert(lim:u-k<k)by lia. pose proof(proj2(spoke _ _ lim))as e.
     replace(k+(u-k))with u in e by lia. exists(u-k). auto.
 - destruct(locate k u v lt ltac:(lia))as [i [less [j [hj h]]]].
   destruct(shift k i less j hj)as [[z [hz t]]|[z [hz t]]].
   + left. exists z. split;[assumption|]. destruct h as [[h a]|[h a]],t as [[t b]|[t b]];[left|right|right|left];split;congruence.
   + right. exists i. split;[assumption|]. exists z. split;[assumption|]. destruct h as [[h a]|[h a]],t as [[t b]|[t b]];[left|right|right|left];split;congruence.
Qed.
