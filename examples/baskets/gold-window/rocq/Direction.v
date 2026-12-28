From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector.
Import ListNotations.
Open Scope Z_scope.

Definition Common(a b c d:Z):=
 exists x y r s:Z,0<x /\ 0<=y /\ 0<r /\ 0<s /\ a=r*x /\ b=r*y /\ c=s*x /\ d=s*y.
Theorem exchange {a b c d:Z}(g:Common a b c d):Common c d a b.
Proof. destruct g as[x[y[r[s h]]]]. exists x,y,s,r;tauto. Qed.
Theorem subtract {a b c d:Z}(gt:0<a)(t:a<c)(u:0<=b)(m:a*d=b*c):b<=d.
Proof. nia. Qed.
Theorem rise {a b c d:Z}(g:Common a b(c-a)(d-b)):Common a b c d.
Proof.
 destruct g as[x[y[r[s h]]]]. exists x,y,r,(s+r). nia.
Qed.
Theorem by_sum {a b c d:Z}(k:nat)(z:a+c<=Z.of_nat k)(g:0<a)(u:0<=b)(v:0<c)(t:0<=d)
 (m:a*d=b*c):Common a b c d.
Proof.
 revert a b c d z g u v t m. induction k as[|k ih];intros a b c d z g u v t m;[lia|].
 destruct(Z.lt_trichotomy a c)as[l|[q|l]].
 - apply rise;apply ih;nia.
 - subst c;exists a,b,1,1;nia.
 - apply exchange;apply rise;apply ih;nia.
Qed.
Theorem scale (r x y:Z):norm(r*x)(r*y)=norm x y*r*r.
Proof. unfold norm;ring. Qed.
Definition Related(i j:Z):=exists t r s:Z,0<t /\ 0<r /\ r<s /\ i=t*r*r /\ j=t*s*s.
Theorem shared {i j:Z}(u:0<i)(w:i<j)(e:profile i j):Related i j.
Proof.
 destruct(wedge u(proj1 e))as[a[b h]].
 destruct(proj1(proj2 e)_ _ h)as[c[d[f m]]].
 destruct(by_sum(a:=a)(b:=b)(c:=c)(d:=d)(Z.to_nat(a+c))(ltac:(lia))(proj1 h)(proj1(proj2 h))(proj1 f)(proj1(proj2 f))m)
    as[x[y[r[s[z[t[v[k[p[q[l g]]]]]]]]]]].
 destruct h as[_[_ m1]],f as[_[_ m2]].
 rewrite p,q,scale in m1. rewrite l,g,scale in m2.
 assert(j1:0<norm x y)by(unfold norm;nia).
 assert(ds:r<s).
 { destruct(Z_le_gt_dec s r)as[a'|a'];[|lia].
   pose proof(Z.mul_le_mono_nonneg_l _ _ (norm x y)(ltac:(lia))a')as u'.
   pose proof(Z.mul_le_mono_nonneg_r _ _ s(ltac:(lia))u').
   pose proof(Z.mul_le_mono_nonneg_l _ _ (norm x y*r)(ltac:(nia))a');lia. }
 exists(norm x y),r,s;lia.
Qed.
