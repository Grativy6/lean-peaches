From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve Race.
Import ListNotations.
Open Scope Z_scope.

Definition SafeThrough(n m:Z):=forall i j,0<i->i<j->j<=n->~Twins m i j.
Definition rowSafe(m i j:Z):=(j<=?i)||negb(eqD m i j).
Definition table(n m:Z):=forallb(fun j=>forallb(fun i=>rowSafe m i j)(upto n))(upto n).
Definition far(b i:Z):=
 let x:=2291796067500*i mod 6000000000000 in (b<=?x)&&(x<=?6000000000000-b).
Definition check(n b:Z):=forallb(far b)(upto(n-1)).
Theorem indexed {n m:Z}:table n m=true<->SafeThrough n m.
Proof.
 unfold table;rewrite forallb_forall. split.
 - intros a i j t k e f.
   specialize(a j(ltac:(apply within;lia)));rewrite forallb_forall in a;
   specialize(a i(ltac:(apply within;lia))). unfold rowSafe,eqD in a.
   rewrite(proj2(Z.leb_gt j i)k)in a;cbn[orb]in a.
   apply negb_true_iff in a.
   assert(g:(spoke i=?spoke j)&&(gap m i=?gap m j)=true)by(rewrite andb_true_iff,!Z.eqb_eq;exact f).
   congruence.
 - intros g j u. rewrite forallb_forall. intros i v;apply within in u,v;unfold rowSafe,eqD.
   destruct(j<=?i)eqn:p;[reflexivity|]. apply Z.leb_gt in p;cbn[orb]. rewrite negb_true_iff.
   destruct((spoke i=?spoke j)&&(gap m i=?gap m j))eqn:h;[|reflexivity].
   rewrite andb_true_iff,!Z.eqb_eq in h;exact(False_rect _(g i j(proj1 v)p(proj2 u)h)).
Qed.
Theorem separates {n b h:Z}(g:check n b=true)(v:0<h)(w:h<n)(z:Z):
 b<=delta h z \/ delta h z<= -b.
Proof.
 unfold check in g;rewrite forallb_forall in g;specialize(g h(ltac:(apply within;lia))).
 unfold far in g;rewrite andb_true_iff,!Z.leb_le in g.
 pose proof(Z.div_mod(2291796067500*h)6000000000000(ltac:(lia)))as t.
 unfold delta;destruct(Z_le_gt_dec z(2291796067500*h/6000000000000));lia.
Qed.
Theorem grant {n m b:Z}(s:check n b=true)(v:0<m)(u:1000000000000<=m*(b-n)):SafeThrough n m.
Proof.
 intros i j x y k e. destruct(strip x y v e)as[z[r g]].
 destruct(separates(h:=j-i)s(ltac:(lia))(ltac:(lia))z);nia.
Qed.
Theorem later {k n m b:Z}(s:check n b=true)(v:0<k)(a:1000000000000<=k*(b-n))
 (d:n<=b)(r:k<=m):SafeThrough n m.
Proof. apply(grant s);nia. Qed.
Theorem far377 :check 377 11516272500=true.
Proof. vm_compute;reflexivity. Qed.
Theorem far17 :check 17 200000000017=true.
Proof. vm_compute;reflexivity. Qed.
Theorem works377 {m:Z}(a:87<=m):SafeThrough 377 m.
Proof. apply(later(k:=87)far377);lia. Qed.
Theorem works17 {m:Z}(a:5<=m):SafeThrough 17 m.
Proof. apply(later(k:=5)far17);lia. Qed.
Definition bets:list Z:=[48;89;7;109;37].
Definition bad(m:Z):=existsb(fun i=>(0<?i)&&(i+233<=?377)&&eqD m i(i+233))bets.
Theorem alternatives :forallb bad(upto 86)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem blocked {m:Z}(a:0<m)(b:m<87):~SafeThrough 377 m.
Proof.
 pose proof alternatives as t;rewrite forallb_forall in t;specialize(t m(ltac:(apply within;lia))).
 unfold bad in t;rewrite existsb_exists in t;destruct t as[i[_ c]].
 unfold eqD in c. rewrite !andb_true_iff,!Z.eqb_eq,Z.ltb_lt,Z.leb_le in c.
 intro q;apply(q i(i+233));[lia|lia|lia|unfold Twins;tauto].
Qed.
Theorem full_disk {m:Z}(a:0<m):SafeThrough 377 m<->87<=m.
Proof. split;[intro h;destruct(Z_le_gt_dec 87 m);[assumption|exact(False_rect _(blocked a(ltac:(lia))h))]|apply works377]. Qed.
Theorem tiny {m:Z}(a:0<m):SafeThrough 17 m<->3<=m.
Proof.
 split.
 - intro h;apply indexed in h;destruct(Z_le_gt_dec 3 m);[lia|].
   assert(d:m=1 \/ m=2)by lia;destruct d as[->| ->];vm_compute in h;discriminate.
 - intro h;destruct(Z_le_gt_dec 5 m);[apply works17;assumption|].
   assert(d:m=3 \/ m=4)by lia;destruct d as[->| ->];apply indexed;vm_compute;reflexivity.
Qed.
Theorem contrary :SafeThrough 24 5 /\ ~SafeThrough 24 6.
Proof. rewrite <- !indexed;vm_compute;split;[reflexivity|discriminate]. Qed.
