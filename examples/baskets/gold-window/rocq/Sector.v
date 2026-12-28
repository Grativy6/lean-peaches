From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell.
Import ListNotations.
Open Scope Z_scope.

Definition ordinate(n a:Z):=(root(4*n-3*a*a)-a)/2.
Definition valid(n a:Z):bool:=
 let b:=ordinate n a in (0<=?b)&&(norm a b=?n).
Definition upto(n:Z):=map(fun i=>Z.of_nat i+1)(seq 0(Z.to_nat n)).
Definition rows(n:Z):=filter(valid n)(upto(root n)).
Definition points(n:Z):=(6*length(rows n))%nat.
Definition occupied(n:Z):=Nat.ltb 0(points n).
Theorem within {a n:Z}:In a(upto n)<->0<a /\ a<=n.
Proof.
 unfold upto;rewrite in_map_iff;split.
 - intros[i[<- t]];apply in_seq in t;lia.
 - intros g;exists(Z.to_nat(a-1));split;[lia|apply in_seq;lia].
Qed.
Theorem bound {a b n:Z}(g:Rep n a b):a*a<=n /\ a<=root n.
Proof.
 unfold Rep,norm in g. pose proof(basic(i:=n)(ltac:(nia)))as t;nia.
Qed.
Theorem extract {a b n:Z}(g:Rep n a b):ordinate n a=b.
Proof.
 pose proof(identity a b)as h;destruct g as[u[v r]]. rewrite r in h;unfold ordinate.
 replace(4*n-3*a*a)with((a+2*b)*(a+2*b))by lia;rewrite square by lia.
 replace(a+2*b-a)with(b*2)by lia. apply Z.div_mul;lia.
Qed.
Theorem occurs {n a:Z}:In a(rows n)<->exists b,Rep n a b.
Proof.
 unfold rows;rewrite filter_In,within. unfold valid;rewrite andb_true_iff,Z.leb_le,Z.eqb_eq.
 split;[intros[[u _][s v]];exists(ordinate n a);now repeat split|].
 intros[b g]. rewrite(extract g);pose proof(bound g);unfold Rep in g;tauto.
Qed.
Theorem entry {n a:Z}(g:In a(rows n)):Rep n a(ordinate n a).
Proof. apply occurs in g;destruct g as[b h];now rewrite(extract h). Qed.
Theorem once (n:Z):NoDup(rows n).
Proof.
 apply NoDup_filter. unfold upto.
 generalize(seq_NoDup(Z.to_nat(root n))0).
 generalize(seq 0(Z.to_nat(root n)));intros l g;induction g as[|i s u v ih];cbn[map];constructor;[|assumption].
 intro t;apply in_map_iff in t;destruct t as[j[e m]]. assert(j=i)by lia;subst;contradiction.
Qed.
Theorem live_test {n:Z}(t:0<n):occupied n=true<->live n.
Proof.
 unfold occupied,points;rewrite Nat.ltb_lt. split.
 - intro p. destruct(rows n)as[|a l]eqn:e;[cbn in p;lia|].
   assert(r:In a(rows n))by(rewrite e;now left).
   apply occurs in r;destruct r as[b g];exists a,b;apply g.
 - intro p;destruct(wedge t p)as[a[b y]].
   assert(r:In a(rows n))by(apply occurs;exists b;assumption).
   destruct(rows n);[contradiction|cbn;lia].
Qed.
Definition aligns(n m:Z):=forallb(fun a=>existsb(fun c=>a*ordinate m c=?ordinate n a*c)(rows m))(rows n).
Definition unscaled(n m:Z):=occupied n&&aligns n m&&aligns m n.
Theorem matches_pair {n m:Z}:aligns n m=true<->covers n m.
Proof.
 unfold aligns;rewrite forallb_forall;split.
 - intros g a b r;specialize(g a(proj2 occurs(ex_intro _ b r))).
   apply existsb_exists in g;destruct g as[c[t y]]. rewrite Z.eqb_eq,(extract r)in y.
   exists c,(ordinate m c);exact(conj(entry t)y).
 - intros e a g;destruct(e _ _(entry g))as[c[d[r p]]].
   apply existsb_exists;exists c;split;[apply occurs;exists d;assumption|].
   now rewrite Z.eqb_eq,(extract r).
Qed.
Theorem match_iff {n m:Z}(t:0<n):unscaled n m=true<->profile n m.
Proof. unfold unscaled,profile;rewrite !andb_true_iff,(live_test t),!matches_pair;tauto. Qed.
