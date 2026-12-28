From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve.
Import ListNotations.
Open Scope Z_scope.

Definition Pool:=Z->Z->Prop.
Definition raw:Pool:=fun _ _=>True.
Definition active:Pool:=fun x y=>live x /\ live y.
Definition counted:Pool:=fun x y=>live x /\ live y /\ points x=points y.
Definition Earliest(R:Pool)(a b:Z):=0<a /\ a<b /\ Twins 1000 a b /\ R a b /\
 forall i j,0<i->i<j->Twins 1000 i j->R i j->b<=j.
Definition duel(i:Z):=eqD 1000 i(i+4181).
Definition both(i:Z):=occupied i&&occupied(i+4181).
Definition sameCount(i:Z):=both i&&Nat.eqb(points i)(points(i+4181)).
Theorem cut0 :forallb(fun i=>negb(duel i))(upto 2)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cut1 :forallb(fun i=>negb(duel i&&both i))(upto 150)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cut2 :forallb(fun i=>negb(duel i&&sameCount i))(upto 267)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem narrow_first {i j:Z}(a:0<i)(b:i<j)(v:j<4450)(g:Twins 1000 i j):
 j=i+4181 /\ duel i=true.
Proof.
 pose proof(gaps a b(ltac:(lia))g)as s. unfold six in s.
 assert(t:j=i+4181)by lia;subst j. split;[reflexivity|].
 unfold duel,eqD;rewrite andb_true_iff,!Z.eqb_eq;exact g.
Qed.
Theorem hit1 {i:Z}(a:0<i):both i=true<->active i(i+4181).
Proof. unfold both;rewrite andb_true_iff,(live_test a),(live_test(n:=i+4181)(ltac:(lia)));reflexivity. Qed.
Theorem hit2 {i:Z}(a:0<i):sameCount i=true<->counted i(i+4181).
Proof. unfold sameCount,counted;rewrite andb_true_iff,(hit1 a),Nat.eqb_eq;unfold active;tauto. Qed.
Theorem plain :Earliest raw 3 4184.
Proof.
 split;[lia|split;[lia|split;[apply agree;vm_compute;reflexivity|split;[exact I|]]]].
 intros i j a b h _. destruct(Z_le_gt_dec 4184 j)as[e|e];[exact e|].
 destruct(narrow_first a b(ltac:(lia))h)as[m f].
 pose proof cut0 as k;rewrite forallb_forall in k;specialize(k i(ltac:(apply within;lia))).
 rewrite f in k;discriminate.
Qed.
Theorem living :Earliest active 151 4332.
Proof.
 split;[lia|split;[lia|split;[apply agree;vm_compute;reflexivity|split]]].
 - exact(proj1(hit1(i:=151)(ltac:(lia)))(ltac:(vm_compute;reflexivity))).
 - intros i j a b h d. destruct(Z_le_gt_dec 4332 j)as[e|e];[exact e|].
   destruct(narrow_first a b(ltac:(lia))h)as[m f]. subst j.
   pose proof cut1 as k;rewrite forallb_forall in k;specialize(k i(ltac:(apply within;lia))).
   rewrite f,(proj2(hit1 a)d) in k;discriminate.
Qed.
Theorem census :Earliest counted 268 4449.
Proof.
 split;[lia|split;[lia|split;[apply agree;vm_compute;reflexivity|split]]].
 - exact(proj1(hit2(i:=268)(ltac:(lia)))(ltac:(vm_compute;reflexivity))).
 - intros i j a b h d. destruct(Z_le_gt_dec 4449 j)as[e|e];[exact e|].
   destruct(narrow_first a b(ltac:(lia))h)as[m f]. subst j.
   pose proof cut2 as k;rewrite forallb_forall in k;specialize(k i(ltac:(apply within;lia))).
   rewrite f,(proj2(hit2 a)d) in k;discriminate.
Qed.
Theorem petals :Earliest profile 3025 20736.
Proof.
 split;[lia|split;[lia|split;[apply agree;vm_compute;reflexivity|split]]].
 - apply(proj1(match_iff(n:=3025)(m:=20736)(ltac:(lia))));vm_compute;reflexivity.
 - intros i j a b h d. destruct(Z_le_gt_dec 20736 j);[assumption|exfalso;apply(safe a b (ltac:(lia)) h d)].
Qed.
