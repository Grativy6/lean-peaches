From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave Echo.
Import ListNotations.
Open Scope Z_scope.

Fixpoint pair(k:nat):Z*Z:=
 match k with O=>(0,1)|S i=>let (x,y):=pair i in (y,x+y)end.
Definition fib(k:nat):=fst(pair k).
Theorem next (k:nat):fib((k+2)%nat)=fib((k+1)%nat)+fib k.
Proof.
 unfold fib;replace(k+2)%nat with(S(S k))by lia;replace(k+1)%nat with(S k)by lia;
 cbn[pair];destruct(pair k);cbn[fst];ring.
Qed.
Theorem double (k:nat):
 fib((2*k+1)%nat)=fib k*fib k+fib((k+1)%nat)*fib((k+1)%nat) /\
 fib((2*k+2)%nat)=fib((k+2)%nat)*fib((k+2)%nat)-fib k*fib k.
Proof.
 induction k as[|k[a b]];[now split|].
 replace(2*S k+1)%nat with(2*k+1+2)%nat by lia.
 replace(2*S k+2)%nat with(2*k+2+2)%nat by lia.
 rewrite(next (2*k+2)%nat),(next (2*k+1)%nat).
 replace(2*k+2+1)%nat with(2*k+1+2)%nat by lia.
 rewrite(next (2*k+1)%nat).
 replace(2*k+1+1)%nat with(2*k+2)%nat by lia.
 replace(S k)with(k+1)%nat by lia.
 rewrite a,b,(next (k+1)%nat).
 replace(k+1+1)%nat with(k+2)%nat by lia;rewrite(next k);split;ring.
Qed.
Theorem return_distance (k:nat):
 fib((k+2)%nat)*fib((k+2)%nat)-fib k*fib k=fib((2*k+2)%nat).
Proof. exact(eq_sym(proj2(double k))). Qed.
Theorem golden_pair :Earliest profile(fib 10*fib 10)(fib 12*fib 12).
Proof. exact petals. Qed.
Theorem ribbon :
 display 10000 (fib 11*fib 11)=(3,3167) /\
 display 10000 (fib 13*fib 13)=(3,3167) /\
 profile(fib 11*fib 11)(fib 13*fib 13).
Proof.
 split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|]].
 apply match_iff;vm_compute;reflexivity.
Qed.
