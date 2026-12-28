From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave Echo Double Plate Rays.
Import ListNotations.
Open Scope Z_scope.

Definition spot(h:Z):=(h=?2584)||(h=?4181)||far 1039000000 h.
Theorem all_slots :forallb spot(upto 4448)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem floor_price :check 4449 641782500=true.
Proof. vm_compute;reflexivity. Qed.
Theorem after (m:Z)(u:1559<=m):Block 4449 m.
Proof. apply(uniform(k:=1559)floor_price);lia. Qed.
Theorem close_pair {i j m:Z}(a:0<=i)(v:i<j)(t:963<=m)(h:j-i<4449)(e:Twins m i j):
 j-i=2584 \/ j-i=4181.
Proof.
 pose proof all_slots as p;rewrite forallb_forall in p;specialize(p (j-i)(ltac:(apply within;lia))).
 unfold spot in p;rewrite !orb_true_iff,!Z.eqb_eq in p;destruct p as[p|p];[assumption|].
 unfold far in p;rewrite andb_true_iff,!Z.leb_le in p.
 destruct(relative(m:=m)a v(ltac:(lia))e)as[z[u w]].
 pose proof(Z.div_mod(2291796067500*(j-i))6000000000000(ltac:(lia))).
 assert(l:1039000000<=delta(j-i)z \/ delta(j-i)z<= -1039000000).
 { unfold delta;destruct(Z_le_gt_dec z(2291796067500*(j-i)/6000000000000));lia. }
 destruct l;nia.
Qed.
Theorem specific {i j m:Z}(a:0<=i)(v:i<j)(t:0<m)(e:Twins m i j):
 exists z,2*(m*(9*(j-i)-6*z))-2<=floor(m*(j-i)) /\
  floor(m*(j-i))<=2*(m*(9*(j-i)-6*z))+1.
Proof.
 destruct(projection e)as[z d]. assert(p:0<m*(j-i))by nia.
 pose proof(subadd(x:=m*i)(y:=m*(j-i))(ltac:(nia))(ltac:(nia)))as f.
 replace(m*i+m*(j-i))with(m*j)in f by ring.
 pose proof(strip_root p)as r.
 assert(u:2*(near(m*j)-near(m*i))-2<=floor(m*(j-i)) /\
    floor(m*(j-i))<=2*(near(m*j)-near(m*i))+1).
 { unfold near;fold(floor(m*j));fold(floor(m*i)).
   pose proof(Z.div_mod(floor(m*i)+1)2(ltac:(lia)));pose proof(Z.mod_pos_bound(floor(m*i)+1)2(ltac:(lia))).
   pose proof(Z.div_mod(floor(m*j)+1)2(ltac:(lia)));pose proof(Z.mod_pos_bound(floor(m*j)+1)2(ltac:(lia)));lia. }
 exists z;rewrite <-d;assumption.
Qed.
Theorem ruled {i m:Z}(a:0<=i)(t:963<=m)(e:Twins m i(i+2584)):False.
Proof.
 destruct(Z.eq_dec m 963)as[q|q].
 - subst m;destruct(specific(m:=963)(j:=i+2584)a(ltac:(lia))(ltac:(lia))e)as[z f].
   replace(i+2584-i)with 2584 in f by lia;replace(floor(963*2584))with 33385281 in f by reflexivity;lia.
 - destruct(relative(m:=m)(j:=i+2584)a(ltac:(lia))(ltac:(lia))e)as[z[u w]].
   replace(i+2584-i)with 2584 in u,w by lia.
   assert(l:1038420000<=delta 2584 z \/ delta 2584 z<= -1038420000)by(unfold delta;lia).
   destruct l;nia.
Qed.
Theorem few (m:Z)(t:963<=m):SafeThrough 4184 m<->forall i,0<i->i<=3->~Twins m i(i+4181).
Proof.
 split.
 - intros a i u v;apply a;lia.
 - intros g i j a b f h;destruct(close_pair(i:=i)(j:=j)(ltac:(lia))b t(ltac:(lia))h)as[p|p].
   + replace j with(i+2584)in h by lia;exact(ruled(i:=i)(ltac:(lia))t h).
   + replace j with(i+4181)in h by lia;exact(g i a(ltac:(lia))h).
Qed.
Definition check3(m:Z):=forallb(fun i=>negb(eqD m i(i+4181)))(upto 3).
Theorem check_iff {m:Z}(t:963<=m):check3 m=true<->SafeThrough 4184 m.
Proof.
 unfold check3;rewrite forallb_forall,(few m t). split.
 - intros q i a b h;specialize(q i(ltac:(apply within;lia))).
   unfold eqD in q;destruct h as[h j];rewrite h,j,!Z.eqb_refl in q;discriminate.
 - intros q i r;apply within in r. unfold eqD;apply negb_true_iff.
   destruct((spoke i=?spoke(i+4181))&&(gap m i=?gap m(i+4181)))eqn:k;[|reflexivity].
   exfalso;apply(q i(proj1 r)(proj2 r));rewrite andb_true_iff,!Z.eqb_eq in k;assumption.
Qed.
Theorem first_win :SafeThrough 4184 963.
Proof. apply check_iff;[lia|vm_compute;reflexivity]. Qed.
Theorem last_failure :Twins 1537 1 4182.
Proof. apply agree;vm_compute;reflexivity. Qed.
Theorem patch :forallb(fun i=>check3(i+1537))(upto 21)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem tail {m:Z}(g:1538<=m):SafeThrough 4184 m.
Proof.
 destruct(Z_le_gt_dec 1559 m)as[u|u];[intros i j a b c;apply(after m u);lia|].
 pose proof patch as d;rewrite forallb_forall in d;specialize(d (m-1537)(ltac:(apply within;lia))).
 replace(m-1537+1537)with m in d by lia;apply check_iff;[lia|exact d].
Qed.
Theorem threshold {m:Z}:(forall i,m<=i->SafeThrough 4184 i)<->1538<=m.
Proof.
 split.
 - intro k;destruct(Z_le_gt_dec 1538 m)as[a|a];[assumption|].
   exfalso;apply(k 1537(ltac:(lia))1 4182);[lia|lia|lia|exact last_failure].
 - intros k i g;apply tail;lia.
Qed.
