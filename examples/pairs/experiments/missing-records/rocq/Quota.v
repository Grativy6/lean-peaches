From Stdlib Require Import Arith List Lia Bool.
Require Import Tally Pulse Openings.
Import ListNotations.
Definition pairIn (i j:nat) (es:list Edge):=In(i,j)es \/ In(j,i)es.
Definition revEdge (e:Edge) := (snd e,fst e).
Definition bothWays es:=es++map revEdge es.
Definition allArcs n (es:list Edge):=forall i j,i<n->j<n->i<>j->In(i,j) es.
Fixpoint dest x (es:list Edge):list nat:=match es with
 | []=>[]
 | (i,j)::l=>if i=?x then j::dest x l else dest x l end.

Lemma inBoth i j es:In(i,j)(bothWays es)<->pairIn i j es.
Proof.
 unfold bothWays,pairIn. rewrite in_app_iff,in_map_iff. split.
 - intros [u|[[a b][e v]]];[now left|]. cbn in e. injection e as -> ->. now right.
 - intros [u|v];[now left|]. right. exists(j,i). auto.
Qed.
Theorem openedFirst x y i j b l (ne:i<>j)(asked:In(i,j)(taps x y b l)):
 ((i=x /\ j=y) \/ (i=y /\ j=x)) \/ pairIn i j(opened x y l).
Proof.
 revert x y b asked. induction l as [|z l ih];intros x y b asked;[contradiction|].
 cbn [taps]in asked. cbn [opened].
 destruct(z=?y);[exact(ih _ _ _ asked)|].
 assert(move:(z=x /\ b=true /\ (i,j)=(x,y)) \/ In(i,j)(taps y z false l)).
 { destruct((z=?x)&&b)eqn:t;[|now right].
   rewrite andb_true_iff,Nat.eqb_eq in t.
   destruct asked as [e|u];[left;intuition congruence|now right]. }
 destruct move as [[_ [_ e]]|u];[injection e as -> ->;auto|].
 destruct(ih _ _ _ u)as [fresh|before].
 - destruct(Nat.eqb_spec z x)as [->|diff];[left;tauto|].
   right. unfold pairIn. cbn [In]. intuition congruence.
 - right. destruct(z=?x);[assumption|unfold pairIn in *;cbn [In];tauto].
Qed.
Theorem allOpen n S (hit:covers n S):allArcs n(bothWays(bank S)).
Proof.
 intros i j hi hj ne.
 specialize(hit _ _ hi hj ne). apply in_flat_map in hit. destruct hit as [s [v m]].
 destruct(openedFirst _ _ _ _ _ _ ne m)as [e|e];[intuition congruence|].
 apply inBoth. destruct e;[left|right];apply in_flat_map;exists s;auto.
Qed.
Lemma dest_mem i j es (found:In(i,j)es):In j(dest i es).
Proof.
 induction es as [|[x y]es ih];[contradiction|].
 destruct found as [e|v].
 - injection e as -> ->. cbn [dest]. rewrite Nat.eqb_refl. now left.
 - cbn [dest]. destruct(x=?i);[right|];now apply ih.
Qed.
Lemma countD n es:sum n(fun i=>length(dest i es))<=length es.
Proof.
 induction es as [|[x y]es ih].
 - cbn [dest length]. rewrite constant. lia.
 - assert(step:forall i,i<n->length(dest i((x,y)::es))=length(dest i es)+one x i).
   { intros i _. unfold one. cbn [dest]. destruct(Nat.eqb_spec x i),(Nat.eq_dec x i);
      cbn [length];lia. }
   assert(bound:sum n(one x)<=1).
   { destruct(lt_dec x n)as [valid|no];[rewrite unit by assumption;lia|].
     assert(zero:forall i,i<n->one x i=0)by(intros i hi;unfold one;destruct(Nat.eq_dec x i);lia).
     rewrite (Tally.same _ _ _ zero),constant. lia. }
   pose proof(Tally.same _ _ _ step)as eq. rewrite add in eq.
   change(sum n(fun i=>length(dest i((x,y)::es)))<=S(length es)).
   eapply Nat.le_trans;[exact(Nat.eq_le_incl _ _ eq)|]. lia.
Qed.
Theorem count n es (cover:allArcs n es):n*(n-1)<=length es.
Proof.
 assert(row:forall i,i<n->n-1<=length(dest i es)).
 { intros i hi. assert(sub:incl(seq 0 n)(i::dest i es)).
   { intros j mem. apply in_seq in mem.
     destruct(Nat.eq_dec i j)as [e|ne];[left;congruence|].
     right. apply dest_mem. apply cover;lia. }
   pose proof(NoDup_incl_length(seq_NoDup _ _)sub)as lim.
   rewrite length_seq in lim. cbn [length]in lim. lia. }
 pose proof(mono _ _ _ row). rewrite constant,Nat.mul_comm in H.
 pose proof(countD n es). lia.
Qed.

Definition needed n:=(n+1)/2.
Definition bill n:=(5*(n*(n-1))+1)/2+needed n.
Theorem lower n S (size:2<=n)(ok:permitted n S)(hit:covers n S):
 needed n<=length S /\ 5*(n*(n-1))+2*length S<=2*total S /\ bill n<=total S.
Proof.
 pose proof(count _ _(allOpen _ _ hit))as first.
 unfold bothWays in first. rewrite length_app,length_map in first.
 pose proof(invoice S)as price. pose proof(count n(allTests S)hit)as all.
 pose proof(distinctCost _ _ ok)as per.
 assert(n<=2*length S)by nia.
 unfold bill,needed.
 pose proof(Nat.div_mod(n+1)2 ltac:(lia)). pose proof(Nat.mod_upper_bound(n+1)2 ltac:(lia)).
 pose proof(Nat.div_mod(5*(n*(n-1))+1)2 ltac:(lia)).
 pose proof(Nat.mod_upper_bound(5*(n*(n-1))+1)2 ltac:(lia)). lia.
Qed.
