From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave Echo Double Plate.
Import ListNotations.
Open Scope Z_scope.

Definition cell(m a b:Z):=m*a/(a+b).
Definition tag(m a b:Z):=cell m a b mod m.
Definition small(a b:Z):=0<a /\ 0<=b /\ norm a b<=65535.
Definition Works(k:nat):=forall a b c d,small a b->small c d->
 (tag(2^Z.of_nat k)a b=tag(2^Z.of_nat k)c d<->a*d=b*c).
Theorem cap {a b:Z}(p:small a b):0<a+b /\ a+b<=295.
Proof.
 unfold small in p.
 assert(g:3*((a+b)*(a+b))+(a-b)*(a-b)=4*norm a b)by(unfold norm;ring).
 pose proof(Z.square_nonneg(a-b));nia.
Qed.
Theorem part {a b m:Z}(p:small a b):
 cell m a b*(a+b)<=m*a /\ m*a<(cell m a b+1)*(a+b).
Proof.
 pose proof(cap p)as t;unfold cell.
 pose proof(Z.div_mod(m*a)(a+b)(ltac:(lia)));pose proof(Z.mod_pos_bound(m*a)(a+b)(ltac:(lia)));nia.
Qed.
Theorem bounds {a b m:Z}(p:small a b)(g:131072<=m):1<=cell m a b /\ cell m a b<=m.
Proof. pose proof(cap p);pose proof(part(m:=m)p);unfold small in p;nia. Qed.
Theorem unwrap {x y m:Z}(_g:131072<=m)(h:1<=x /\ x<=m)(j:1<=y /\ y<=m)(a:x mod m=y mod m):x=y.
Proof.
 destruct(Z.eq_dec x m)as[->|v],(Z.eq_dec y m)as[->|w];try reflexivity;
 try rewrite Z.mod_same in a by lia;repeat rewrite Z.mod_small in a by lia;lia.
Qed.
Theorem opposite {a b c d m k:Z}(x:0<a+b)(y:0<c+d)(v:(a+b)*(c+d)<m)
 (h:k*(a+b)<=m*a)(e:m*c<(k+1)*(c+d)):b*c<=a*d.
Proof.
 destruct(Z_le_gt_dec(b*c)(a*d));[assumption|].
 pose proof(proj1(Z.mul_lt_mono_pos_r _ _ _ x)e).
 pose proof(Z.mul_le_mono_nonneg_r _ _ (c+d)(ltac:(lia))h).
 assert(0<m)by nia.
 pose proof(Z.mul_le_mono_nonneg_l (a*d+1)(b*c)m(ltac:(lia))(ltac:(lia)));nia.
Qed.
Theorem aligned {a b c d m:Z}(x:small a b)(y:small c d)(v:a*d=b*c):cell m a b<=cell m c d.
Proof.
 pose proof(cap x);pose proof(cap y).
 pose proof(Z.mul_le_mono_nonneg_r _ _ (c+d)(ltac:(lia))(proj1(part(m:=m)x)))as h.
 assert(q:cell m a b*(c+d)<=m*c).
 { apply(proj2(Z.mul_le_mono_pos_r _ _ (a+b)(ltac:(lia)))).
   pose proof(f_equal(fun z=>m*z)v);cbn beta in H1;nia. }
 unfold cell at 2. apply Z.div_le_lower_bound;nia.
Qed.
Theorem faithful {a b c d m:Z}(x:small a b)(y:small c d)(g:131072<=m):
 tag m a b=tag m c d<->a*d=b*c.
Proof.
 split.
 - intro q. pose proof(unwrap g(bounds x g)(bounds y g)q)as h.
   pose proof(part(m:=m)x)as u;pose proof(part(m:=m)y)as v;rewrite h in u.
   pose proof(cap x). pose proof(cap y).
   assert(z:(a+b)*(c+d)<m)by nia.
   assert(z':(c+d)*(a+b)<m)by nia.
   pose proof(opposite(proj1(cap x))(proj1(cap y))z(proj1 u)(proj2 v)).
   pose proof(opposite(proj1(cap y))(proj1(cap x))z'(proj1 v)(proj2 u));nia.
 - intro v;unfold tag;f_equal;apply Z.le_antisymm;[apply(aligned x y v)|].
   apply(aligned y x);nia.
Qed.
Theorem divide {a b m k:Z}(u:0<k)(x:small a b):
 cell(m*k)a b/k=cell m a b.
Proof.
 pose proof(cap x);unfold cell;rewrite Z.div_div by lia.
 replace(m*k*a)with(m*a*k)by ring;apply Z.div_mul_cancel_r;lia.
Qed.
Theorem minimum (k:nat):Works k<->(17<=k)%nat.
Proof.
 split.
 - intro h;destruct(Nat.le_gt_cases 17 k)as[t|t];[assumption|].
   assert(e:16=Z.of_nat k+(16-Z.of_nat k))by lia.
   assert(r:cell(2^16)51 205=cell(2^16)52 209)by reflexivity.
   rewrite e,Z.pow_add_r in r by lia.
   set(m:=2^Z.of_nat k);set(d:=2^(16-Z.of_nat k)).
   assert(g:0<d)by(unfold d;apply Z.pow_pos_nonneg;lia).
   assert(a:small 51 205)by(unfold small,norm;lia).
   assert(b:small 52 209)by(unfold small,norm;lia).
   fold m d in r.
   pose proof(f_equal(fun w=>w/d)r)as y. cbn beta in y.
   rewrite(divide(m:=m)g a),(divide(m:=m)g b)in y.
   assert(z:51*209=205*52)by(apply(proj1(h _ _ _ _ a b));unfold tag;fold m;now rewrite y).
   lia.
 - intros g a b c d x y. apply(faithful x y).
   change(2^17<=2^Z.of_nat k);apply Z.pow_le_mono_r;lia.
Qed.
