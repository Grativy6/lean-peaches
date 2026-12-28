From Stdlib Require Import Arith Bool Lia.
Require Import StrictOrder RankBand.
Definition Link:=nat->nat.
Definition uncertain {n}(a b:Order n)(f:Link)i:=rank a i<=f i /\ f i<rank b i.
Definition change {n}(a b:Order n)(f:Link)i:=bit((rank a i<=?f i)&&(f i<?rank b i)).
Definition fixed {n}(a b:Order n)(f:Link)k:=exists r,inside a b r /\ score r f=k.
Definition stable {n}(a b:Order n):=forall f,Matching n f->score a f=score b f.

Theorem ledger n(a b:Order n)(h:before a b)(f:Link)k:
 score(mix a b h k)f=score b f+total(Nat.min n k)(change a b f).
Proof.
 assert(aux:forall m,m<=n->
    total m(fun i=>bit(rank(mix a b h k)i<=?f i))=
    total m(fun i=>bit(rank b i<=?f i))+total(Nat.min m k)(change a b f)).
 { intro m;induction m as[|m ih];intro le;[reflexivity|].
   specialize(ih ltac:(lia)).
   destruct(Nat.lt_ge_cases m k)as[cut|cut].
   - rewrite(Nat.min_l (S m) k ltac:(lia)). rewrite Nat.min_l in ih by lia.
     cbn[total]. rewrite ih.
     assert(add:bit(rank(mix a b h k)m<=?f m)=bit(rank b m<=?f m)+change a b f m).
     { pose proof(h m le). cbn[mix rank]. rewrite(proj2(Nat.ltb_lt _ _)cut).
       unfold change,bit.
       destruct(Nat.leb_spec(rank a m)(f m)),(Nat.leb_spec(rank b m)(f m)),
         (Nat.ltb_spec(f m)(rank b m));cbn;lia. }
     lia.
   - rewrite(Nat.min_r (S m) k ltac:(lia)). rewrite Nat.min_r in ih by lia.
     cbn[total];rewrite ih.
     assert(eq:rank(mix a b h k)m=rank b m).
     { cbn[mix rank]. now rewrite(proj2(Nat.ltb_ge _ _)cut). }
     rewrite eq;lia. }
 apply aux;lia.
Qed.

Theorem fullChange n(a b:Order n)(h:before a b)(f:Link):
 score a f=score b f+total n(change a b f).
Proof.
 assert(e:forall m,m<=n->total m(fun i=>bit(rank a i<=?f i))=
  total m(fun i=>bit(rank(mix a b h n)i<=?f i))).
 { intro m;induction m as[|m ih];intro le;[reflexivity|].
   cbn[total];rewrite ih by lia. f_equal.
   cbn[mix rank];now rewrite(proj2(Nat.ltb_lt m n)ltac:(lia)). }
 assert(p:score a f=score(mix a b h n)f)by(apply e;lia).
 rewrite p,ledger,Nat.min_id;reflexivity.
Qed.

Theorem increment n(a b:Order n)(h:before a b)(f:Link)i(lt:i<n):
 score(mix a b h(S i))f=score(mix a b h i)f+change a b f i.
Proof.
 rewrite !ledger,!Nat.min_r by lia. cbn[total];lia.
Qed.

Lemma reach m y(p:Link)(unit:forall i,p i<=1)(le:y<=total m p):
 exists i,i<=m /\ total i p=y.
Proof.
 induction m as[|m ih].
 - exists 0;cbn[total]in *;lia.
 - destruct(Nat.le_gt_cases y(total m p))as[lo|lo].
   + destruct(ih lo)as[i[h eq]]. exists i;split;lia.
   + specialize(unit m). exists(S m);cbn[total]in *;lia.
Qed.

Theorem rangeFixed n(a b:Order n)(h:before a b)(f:Link)k:
 fixed a b f k<->score b f<=k /\ k<=score a f.
Proof.
 split.
 - intros[r[[l u] <-]]. split;now apply monotone.
 - intros[lo hi]. rewrite(fullChange _ _ _ h f)in hi.
   assert(unit:forall i,change a b f i<=1).
   { intro i;unfold change,bit;destruct((rank a i<=?f i)&&(f i<?rank b i));lia. }
   destruct(reach n(k-score b f)_ unit ltac:(lia))as[i[cap eq]].
   exists(mix a b h i);split;[apply between|].
   rewrite ledger,Nat.min_r by lia;lia.
Qed.
Lemma mate n i j(l:i<n)(u:j<n):exists f,Matching n f /\ f i=j.
Proof.
 destruct(Nat.le_gt_cases j i)as[h|h].
 - exists(shift n (i-j));split;[apply shift_matching;lia|].
   unfold shift;destruct(Nat.ltb_spec i(i-j));lia.
 - exists(shift n(n-j+i));split;[apply shift_matching;lia|].
   unfold shift;destruct(Nat.ltb_spec i(n-j+i));lia.
Qed.
Theorem toggle n(a b:Order n)i(h:before a b)(lt:i<n)(diff:rank a i<rank b i):
 exists f,Matching n f /\ score(mix a b h(S i))f=score(mix a b h i)f+1.
Proof.
 pose proof(bound b i lt).
 destruct(mate n i(rank a i)lt ltac:(lia))as[f[ok eq]].
 exists f;split;[exact ok|]. rewrite increment by assumption.
 unfold change;rewrite eq,Nat.leb_refl,(proj2(Nat.ltb_lt _ _)diff);reflexivity.
Qed.
Theorem rigid n(a b:Order n)(h:before a b):
 stable a b <-> forall i,i<n->rank a i=rank b i.
Proof.
 split.
 - intros all i lt. pose proof(h i lt).
   destruct(Nat.eq_dec(rank a i)(rank b i));[assumption|].
   destruct(toggle _ _ _ i h lt ltac:(lia))as[f[ok flip]].
   pose proof(monotone _ _ _ f(proj1(between _ _ _ h(S i)))).
   pose proof(monotone _ _ _ f(proj2(between _ _ _ h i))).
   specialize(all f ok);lia.
 - intros eq f _.
   assert(back:before b a)by(intros i lt;now rewrite eq).
   pose proof(monotone _ _ _ f h);pose proof(monotone _ _ _ f back);lia.
Qed.
