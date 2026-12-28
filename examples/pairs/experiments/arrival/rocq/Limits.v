From Stdlib Require Import ZArith List Bool Lia.
Require Import SevenDesk Damage Profiles.
Import ListNotations.
Open Scope nat_scope.

Theorem partition gs i j:col i j gs +lost i j gs=length gs.
Proof.
 unfold col. induction gs as [|g gs ih];[reflexivity|].
 cbn [gap lost length]. unfold change,miss. destruct Z.eq_dec;lia.
Qed.

Lemma oneBound gs k (adm:fits k gs) (lk:k<=1):
 col ab p gs+col ac p gs+col ad p gs+col bc p gs+col bd p gs+col cd p gs<=k*length gs.
Proof.
 induction gs as [|g gs ih].
 - unfold col;cbn. lia.
 - assert(u:load g<=k).
   { pose proof(adm g (or_introl eq_refl))as r.
     destruct k as [|[|v]];[|apply singleRow;auto|lia].
     destruct r as [a [b [c [d [[_ h] ->]]]]].
     assert (a=0 /\ b=0 /\ c=0 /\ d=0)%Z by lia.
     destruct H as [-> [-> [-> ->]]]. vm_compute;lia. }
   specialize (ih (fun _ e=>adm _ (or_intror e))). unfold load in u. unfold col in *.
   cbn [gap length]. rewrite Nat.mul_succ_r. lia.
Qed.

Theorem assign gs (h:fits 2 gs):exists f:Color->nat,
 length gs=f K0+f K1+f K2+f K3+f K4+f K5 /\
 forall i j,i<>j->f i+f j<=edge i j gs.
Proof.
 induction gs as [|g gs ih].
 - exists (fun _=>0). split;[reflexivity|intros;apply Nat.le_0_l].
 - destruct(doubleRow g (h _ (or_introl eq_refl)))as [u tie].
   destruct(ih (fun _ e=>h _ (or_intror e)))as [f [len bound]].
   exists (fun i=>f i+if eqColor u i then 1 else 0).
   split.
   + destruct u;cbn [length eqColor Color_rec Color_rect];lia.
   + intros i j ne. specialize(bound i j ne).
     unfold edge in *. cbn [lost].
     destruct(eqColor u i) as [eq|no].
     * subst u. destruct(eqColor i j);[contradiction|]. rewrite(tie j ne);lia.
     * destruct(eqColor u j)as [eq|n];[|lia].
       subst u. specialize(tie i no). rewrite(sym j i)in tie. rewrite tie. lia.
Qed.

Lemma halves n:2*(n/2)+n mod 2=n /\ n mod 2<2.
Proof. pose proof(Nat.div_mod n 2 ltac:(lia)). pose proof(Nat.mod_upper_bound n 2 ltac:(lia)). lia. Qed.
Lemma sixBound (f:Color->nat) m (h:forall i j,i<>j->f i+f j<=m):
 f K0+f K1+f K2+f K3+f K4+f K5<=6*(m/2)+m mod 2.
Proof.
 pose proof(h K0 K1 ltac:(discriminate))as ok01.
 pose proof(h K0 K2 ltac:(discriminate))as ok02.
 pose proof(h K0 K3 ltac:(discriminate))as ok03.
 pose proof(h K0 K4 ltac:(discriminate))as ok04.
 pose proof(h K0 K5 ltac:(discriminate))as ok05.
 pose proof(h K1 K2 ltac:(discriminate))as ok12.
 pose proof(h K1 K3 ltac:(discriminate))as ok13.
 pose proof(h K1 K4 ltac:(discriminate))as ok14.
 pose proof(h K1 K5 ltac:(discriminate))as ok15.
 pose proof(h K2 K3 ltac:(discriminate))as ok23.
 pose proof(h K2 K4 ltac:(discriminate))as ok24.
 pose proof(h K2 K5 ltac:(discriminate))as ok25.
 pose proof(h K3 K4 ltac:(discriminate))as ok34.
 pose proof(h K3 K5 ltac:(discriminate))as ok35.
 pose proof(h K4 K5 ltac:(discriminate))as ok45.

 pose proof(halves m).
 destruct (le_gt_dec (f K0) (m/2));[|lia].
 destruct (le_gt_dec (f K1) (m/2));[|lia].
 destruct (le_gt_dec (f K2) (m/2));[|lia].
 destruct (le_gt_dec (f K3) (m/2));[|lia].
 destruct (le_gt_dec (f K4) (m/2));[|lia].
 destruct (le_gt_dec (f K5) (m/2));lia.
Qed.

Theorem twoBound gs n m (h:Safe 2 n m gs):n<=6*(m/2)+m mod 2.
Proof.
 destruct h as [ok [size b]].
 destruct(assign gs ok)as [f [len r]]. rewrite <-size,len.
 apply sixBound. intros i j v. eapply Nat.le_trans;[apply (r i j v)|apply b;apply different].
Qed.

Definition x l:=lost bc bd l+lost ab p l+lost ac ad l.
Definition y l:=lost ab cd l+lost ac bd l+lost ad bc l.
Definition z l:=lost cd p l+lost ac bc l+lost ad bd l.
Theorem triples gs (h:fits 3 gs):length gs<= x gs/2+y gs/2+z gs/2.
Proof.
 induction gs as [|g l ih];[cbn;lia|].
 pose proof(tripleRow _ (h g (or_introl eq_refl)))as q.
 specialize(ih (fun _ v=>h _ (or_intror v))).
 assert(xx:x(g::l)=first g+x l) by(unfold x,first;cbn [lost];lia).
 assert(yy:y(g::l)=second g+y l)by(unfold y,second;cbn [lost];lia).
 assert(zz:z(g::l)=third g+z l) by(unfold z,third;cbn [lost];lia).
 cbn [length]. rewrite xx,yy,zz.
 pose proof(halves(x l)). pose proof(halves(y l)). pose proof(halves(z l)).
 pose proof(halves(first g+x l)). pose proof(halves(second g+y l)). pose proof(halves(third g+z l)).
 unfold triangle in q. lia.
Qed.
Theorem threeBound gs n m (h:Safe 3 n m gs):n<=9*(m/2)+3*(m mod 2).
Proof.
 destruct h as [r [s u]].
 assert(b:forall i j,i<>j->lost i j gs<=m)by auto.
 assert(xx:x gs<=3*m).
 { unfold x. pose proof(b bc bd ltac:(discriminate)). pose proof(b ab p ltac:(discriminate)).
   pose proof(b ac ad ltac:(discriminate)). lia. }
 assert(yy:y gs<=3*m).
 { unfold y. pose proof(b ab cd ltac:(discriminate)). pose proof(b ac bd ltac:(discriminate)).
   pose proof(b ad bc ltac:(discriminate)). lia. }
 assert(zz:z gs<=3*m).
 { unfold z. pose proof(b cd p ltac:(discriminate)). pose proof(b ac bc ltac:(discriminate)).
   pose proof(b ad bd ltac:(discriminate)). lia. }
 pose proof(halves m).
 assert(money:forall k,k<=3*m->k/2<=m+m/2).
 { intros k l. pose proof(halves k). lia. }
 pose proof(money _ xx). pose proof(money _ yy). pose proof(money _ zz).
 pose proof(triples gs r). lia.
Qed.
