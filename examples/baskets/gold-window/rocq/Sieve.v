From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction.
Import ListNotations.
Open Scope Z_scope.

Definition eqD(m i j:Z):=(spoke i=?spoke j)&&(gap m i=?gap m j).
Definition clear(h n:Z):=(20736<=?n+h)||negb(eqD 1000 n(n+h))||negb(unscaled n(n+h)).
Definition candidate(h b d:Z):=(h/b/d)*((b-d)/2)*((b-d)/2).
Definition avoid(h b:Z):=
 if negb(h mod b=?0)then true else
   forallb(fun d=>if negb(h/b mod d=?0)||negb((b-d)mod 2=?0)then true else clear h(candidate h b d))(upto(b-1)).
Definition test(h:Z):=forallb(avoid h)(upto 288).

Theorem factor {r s x h:Z}(u:0<r)(v:r<s)(_a:0<x)(e:h=x*s*s-x*r*r):
 candidate h(s+r)(s-r)=x*r*r /\
 h mod(s+r)=0 /\ (h/(s+r))mod(s-r)=0 /\ ((s+r)-(s-r))mod 2=0.
Proof.
 assert(g:h=x*(s-r)*(s+r))by(rewrite e;ring).
 unfold candidate;rewrite g,!Z.div_mul,!Z.mod_mul by lia.
 replace(s+r-(s-r))with(r*2)by lia;rewrite Z.div_mul,Z.mod_mul by lia;repeat split.
Qed.
Theorem short {x r s:Z}(g:0<x)(v:0<r)(w:r<s)(e:x*s*s<=20736):s+r<=288.
Proof. assert(s*s<=x*s*s)by nia;nia. Qed.
Theorem eliminates {i j:Z}(p:Related i j)(e:j<20736)(k:test(j-i)=true):clear(j-i)i=true.
Proof.
 destruct p as[x[r[s[t[u[v[y z]]]]]]];subst i j.
 pose proof(short t u v(ltac:(lia)))as l.
 unfold test in k;rewrite forallb_forall in k;specialize(k(s+r)(ltac:(apply within;lia))).
 destruct(factor(h:=x*s*s-x*r*r)u v t eq_refl)as[q[m[n f]]].
 unfold avoid in k. rewrite m in k;cbn[negb Z.eqb]in k.
 rewrite forallb_forall in k;specialize(k(s-r)(ltac:(apply within;lia))).
 rewrite n,f,q in k;exact k.
Qed.

Theorem first_test :test 4181=true.
Proof. vm_compute;reflexivity. Qed.
Theorem second_test :test 6765=true.
Proof. vm_compute;reflexivity. Qed.
Theorem third_test :test 10946=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fourth_test :test 13530=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fifth_test :test 15127=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sixth_test :test 17711=true.
Proof. vm_compute;reflexivity. Qed.
Theorem every_gap {h:Z}(a:six h):test h=true.
Proof.
 destruct a as[->|[->|[->|[->|[->| ->]]]]];[exact first_test|exact second_test|exact third_test|exact fourth_test|exact fifth_test|exact sixth_test].
Qed.
Theorem safe {i j:Z}(u:0<i)(v:i<j)(e:j<20736)(a:Twins 1000 i j):~profile i j.
Proof.
 intro p. pose proof(eliminates(shared u v p)e(every_gap(gaps u v(ltac:(lia))a)))as r.
 unfold clear,eqD in r. replace(i+(j-i))with j in r by lia.
 destruct a as[y z]. rewrite(proj2(match_iff u)p),y,z, !Z.eqb_refl in r.
 rewrite(proj2(Z.leb_gt 20736 j)e)in r;discriminate.
Qed.
