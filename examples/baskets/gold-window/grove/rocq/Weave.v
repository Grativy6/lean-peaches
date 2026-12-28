From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve Race Horizon Shift.
Import ListNotations.
Open Scope Z_scope.

Definition mul(p q:Pt):Pt:=(fst p*fst q-snd p*snd q,fst p*snd q+snd p*fst q+snd p*snd q).
Definition star(p:Pt):Pt:=(fst p+snd p,-snd p).
Definition seven:Pt:=(2,1).
Definition thirteen:Pt:=(3,1).
Definition ways(p q:Pt):=[mul p q;mul p(star q);mul(star p)q;mul(star p)(star q)].
Definition routes49:=ways seven seven.
Definition routes91:=ways seven thirteen++ways thirteen seven.
Definition atPt(p q:Pt):=(fst p=?fst q)&&(snd p=?snd q).
Definition tally(l:list Pt)(p:Pt):=length(filter(fun q=>existsb(atPt q)(ring6 p))l).
Theorem norm_mul (p q:Pt):norm(fst(mul p q))(snd(mul p q))=norm(fst p)(snd p)*norm(fst q)(snd q).
Proof. unfold norm,mul;cbn[fst snd];ring. Qed.
Theorem reflect (p:Pt):norm(fst(star p))(snd(star p))=norm(fst p)(snd p).
Proof. unfold star,norm;cbn[fst snd];ring. Qed.
Theorem commute (p q:Pt):mul p q=mul q p.
Proof. unfold mul;f_equal;ring. Qed.
Theorem mixed (p:Pt):mul p(star p)=(norm(fst p)(snd p),0).
Proof. unfold mul,star,norm;cbn[fst snd];f_equal;ring. Qed.
Theorem mod_three (a b:Z):norm a b mod 3=0 \/ norm a b mod 3=1.
Proof.
 replace(norm a b)with((a-b)*(a-b)+3*(a*b))by(unfold norm;ring).
 pose proof(Z.mod_pos_bound(a-b)3(ltac:(lia))).
 pose proof(Z.div_mod(a-b)3(ltac:(lia)))as d.
 assert(f:(a-b)mod 3=0 \/ (a-b)mod 3=1 \/ (a-b)mod 3=2)by lia.
 assert(g:forall x y:Z,(x+3*y)mod 3=x mod 3)by(intros;rewrite(Z.mul_comm 3);apply Z.mod_add;lia).
 rewrite g;rewrite Z.mul_mod by lia. destruct f as[->|[->| ->]];vm_compute;tauto.
Qed.
Theorem skipped {n:Z}(p:n mod 3=2):~live n.
Proof. intros[a[b e]];subst n;pose proof(mod_three a b);lia. Qed.
Theorem required :[points 3;points 7;points 17;points 21;points 28;points 49;points 91]=[6;12;0;12;12;18;24]%nat.
Proof. vm_compute;reflexivity. Qed.
Theorem scale_echo :unscaled 7 28=true /\ unscaled 7 21=false.
Proof. vm_compute;now split. Qed.
Theorem wedge3 :rows 49=[3;5;7] /\ rows 91=[1;5;6;9].
Proof. vm_compute;now split. Qed.
Theorem twins49 :[tally routes49 (3,5);tally routes49 (7,0);tally routes49 (5,3)]=[1;2;1]%nat.
Proof. vm_compute;reflexivity. Qed.
Theorem twins91 :[tally routes91 (1,9);tally routes91 (5,6);tally routes91 (6,5);tally routes91 (9,1)]=[2;2;2;2]%nat.
Proof. vm_compute;reflexivity. Qed.
