From Stdlib Require Import ZArith List Bool Lia.
Require Import SevenDesk CutPairs.
Import ListNotations.
Open Scope nat_scope.

Definition change (a b:Z):nat:=if Z.eq_dec a b then 0 else 1.
Fixpoint gap (x y:row->Z) (gs:list row):nat:=
 match gs with []=>0 | g::tail=> change (x g) (y g)+gap x y tail end.
Definition col i j:=gap (fun g:row=>g i) (fun g=>g j).
Definition fromRow (y g:row):=read g y.

Fixpoint accepts (x:row->Z) (gs:list row) (r:list (option Z)) (t e:nat):Prop:=
 match gs,r with
 | [],[]=>True
 | _::tail,None::rest=>0<e /\ accepts x tail rest t (e-1)
 | g::tail,Some v::rest=>change (x g) v<=t /\ accepts x tail rest (t-change (x g) v) e
 | _,_=>False
 end.

Lemma self x:change x x=0.
Proof. unfold change;destruct(Z.eq_dec x x);congruence. Qed.

Theorem shared x y gs t u e:
 (exists r,accepts x gs r t e /\ accepts y gs r u e) <-> gap x y gs<=t+u+e.
Proof.
 revert t u e. induction gs as [|g gs ih];intros t u e.
 - split;[cbn;intros;lia|intro h;exists [];simpl;auto].
 - cbn [gap]. split.
   + intros [r [a b]]. destruct r as [|[v|] r].
     * contradiction.
     * destruct a as [p a]. destruct b as [q b].
       assert(d:gap x y gs<=t-change (x g)v+(u-change(y g)v)+e)
        by (apply ih;exists r;auto).
       assert(h:change(x g)(y g)<=change(x g)v+change(y g)v).
       { unfold change. repeat destruct Z.eq_dec;try lia;congruence. }
       lia.
     * destruct a as [p a]. destruct b as [q b].
       assert (z:gap x y gs<=t+u+(e-1))by(apply ih;exists r;auto).
       unfold change. destruct Z.eq_dec;lia.
   + intro room. destruct (Z.eq_dec (x g) (y g)) as [eq|ne].
     * rewrite eq,self in room. destruct (proj2(ih t u e)ltac:(lia))as [r [a b]].
       exists (Some (y g)::r). cbn [accepts]. rewrite eq,self,!Nat.sub_0_r. auto with arith.
     * assert (l:change (x g)(y g)=1)by(unfold change;destruct Z.eq_dec;congruence).
       assert (j:change (y g)(x g)=1)by(unfold change;destruct Z.eq_dec;congruence).
       destruct (Nat.eq_dec t 0)as [a|a].
       -- destruct (Nat.eq_dec u 0)as [b|b].
          ++ destruct (proj2(ih t u (e-1))ltac:(lia))as [r [v w]].
             exists(None::r). cbn [accepts]. repeat split;auto;lia.
          ++ destruct (proj2(ih t (u-1) e)ltac:(lia))as [r [v w]].
             exists(Some (x g)::r). cbn [accepts]. rewrite self,j,Nat.sub_0_r. repeat split;auto;lia.
       -- destruct (proj2(ih (t-1) u e)ltac:(lia))as [r [v w]].
          exists(Some (y g)::r). cbn [accepts]. rewrite self,l,Nat.sub_0_r. repeat split;auto;lia.
Qed.

Definition separates gs d:=forall i j:site,i<>j->d<=col i j gs.
Definition protect gs t e:=
 forall x q b c y z r,possible x q b y->possible x q c z->
   accepts (fromRow y) gs r t e -> accepts (fromRow z) gs r t e -> geometry y z.
Definition physicalTest gs t e:=
 forall x q b c y z r,realized y->realized z->possible x q b y->possible x q c z->
   accepts (fromRow y) gs r t e -> accepts (fromRow z) gs r t e -> geometry y z.
Lemma gap_eq i j y z (h:forall g,read g y=read g z <->g i=g j) gs:
 gap (fromRow y) (fromRow z) gs=col i j gs.
Proof.
 unfold col. induction gs as [|g l ih];[reflexivity|].
 cbn [gap]. rewrite ih. unfold change,fromRow.
 specialize(h g). repeat destruct Z.eq_dec; intuition congruence.
Qed.
Lemma need gs t e (ok:physicalTest gs t e):separates gs (2*t+e+1).
Proof.
 intros i j ne. destruct (rivals i j)as [l [r [a [b [u h]]]]].
 destruct (le_lt_dec (2*t+e+1) (col i j gs));[assumption|].
 destruct (proj2(shared (fromRow (shape(porch i j))) (fromRow (shape(dust i j))) gs t t e)
    ltac:(rewrite(gap_eq i j _ _ h);lia))as [w [v k]].
 exfalso. apply ne. apply u. apply agreement;[apply balanced|apply balanced|].
 exact (ok _ _ _ _ _ _ _ l r a b v k).
Qed.
Lemma enough gs t e (ok:separates gs (2*t+e+1)):protect gs t e.
Proof.
 intros x q b c y z r a h l u.
 destruct(restore _ _ _ _ a) as [i [yy _]]. destruct(restore _ _ _ _ h)as [j [zz _]].
 intros s _. rewrite yy,zz.
 destruct(Z.eq_dec(total x) 0)as [zero|nz].
 - unfold bump. rewrite zero. destruct (eqSite s i),(eqSite s j);lia.
 - assert(transfer:forall g,read g y=read g z <-> g i=g j).
   { intro g. rewrite (same_read _ _ _ yy),(same_read _ _ _ zz),!price. split;intro;nia. }
   assert (lim:gap (fromRow y)(fromRow z) gs <= t+t+e)by(apply shared;exists r;auto).
   rewrite(gap_eq i j _ _ transfer)in lim.
   destruct (eqSite i j) as [->|ne];[reflexivity|specialize(ok i j ne);lia].
Qed.
Theorem price gs t e : protect gs t e <-> separates gs (2*t+e+1).
Proof. split;[intros h x z ne;apply(need gs t e);[intros r s u v y w j _ _;apply h|assumption]|apply enough]. Qed.
Theorem actual gs t e : physicalTest gs t e <-> separates gs (2*t+e+1).
Proof. split;[apply need|intros h x q b c y z r _ _;apply(enough _ _ _ h)]. Qed.
