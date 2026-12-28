From Stdlib Require Import Arith Lia Bool.
Require Import TwoCovers ThreeCovers.
Definition Count:=nat->nat.
Definition Album:=nat->Mask.
Definition sum:=accumulate.
Definition mark a j:=if j=?a then 1 else 0.
Definition entries (p:Mask):Count:=fun j=>asN (p j).

Lemma add n g : sum (S n) g=sum n g+g n.
Proof. reflexivity. Qed.
Lemma sum_add n (f g:Count) :
 sum n (fun i=>f i+g i)=sum n f+sum n g.
Proof. induction n; [reflexivity|rewrite !add;lia]. Qed.
Lemma const n c : sum n (fun _=>c)=n*c.
Proof. induction n;[reflexivity|rewrite add,Nat.mul_succ_l;lia]. Qed.
Lemma flip_sum n d (g:nat->Count) :
 sum n (fun j=>sum d (fun i=>g i j))=sum d (fun i=>sum n (g i)).
Proof.
 induction d.
 - change (sum n (fun _=>0)=0). rewrite const;lia.
 - change (sum n (fun j=>sum d (fun i=>g i j)+g d j)=sum d (fun i=>sum n (g i))+sum n (g d)).
   rewrite sum_add,IHd;reflexivity.
Qed.
Lemma mono_sum n (f g:Count) : (forall i,i<n->f i<=g i) -> sum n f<=sum n g.
Proof.
 induction n;[intros;auto|intro H].
 rewrite !add. apply Nat.add_le_mono;[apply IHn;intros|];apply H;lia.
Qed.
Lemma equal n (f g:Count) : (forall i,i<n->f i=g i) -> sum n f=sum n g.
Proof. intro H. apply Nat.le_antisymm;apply mono_sum;intros;rewrite H by auto;auto. Qed.
Lemma at_mark n a : sum n (mark a)=if a<?n then 1 else 0.
Proof.
 induction n;[destruct (Nat.ltb_spec a 0);[lia|reflexivity]|].
 rewrite add,IHn. unfold mark. destruct (Nat.ltb_spec a (S n)),(Nat.ltb_spec a n),(Nat.eqb_spec n a);lia.
Qed.
Lemma tight n (f g:Count) : (forall j,j<n->f j<=g j) -> sum n g<=sum n f ->
 forall i,i<n -> f i=g i.
Proof.
 intros H E i I. destruct (Nat.eq_dec (f i) (g i));[auto|].
 assert (extra:sum n (fun j=>f j+mark i j)<=sum n g).
 { apply mono_sum. intros j J. specialize (H j J).
   unfold mark. destruct (Nat.eqb_spec j i);[subst|];lia. }
 rewrite sum_add,at_mark,(proj2 (Nat.ltb_lt _ _) I) in extra;lia.
Qed.
Lemma lower n c g : (forall i,i<n -> c<=g i) -> n*c<=sum n g.
Proof. intro H. rewrite <-const. apply mono_sum;auto. Qed.
Lemma upper n c g : (forall i,i<n -> g i<=c) -> sum n g<=n*c.
Proof. intro H. rewrite <-const. apply mono_sum;auto. Qed.
Lemma single n k (g:Count) : (forall i,i<n -> g i<=1) ->
 (forall i j,i<n -> j<n -> 0<g i -> 0<g j -> i=j) ->
 (forall i,i<n -> g i<=k) -> sum n g<=k.
Proof.
 intros H U B.
 assert (find:(exists i,i<n /\ 0<g i) \/ (forall i,i<n -> g i=0)).
 { clear H U B. induction n as [|n [[i [I J]]|G]].
   - right;lia.
   - left. exists i;auto.
   - destruct (Nat.eq_dec (g n) 0);[right|left;exists n;lia].
     intros i I. destruct (Nat.eq_dec i n);[subst;auto|apply G;lia]. }
 destruct find as [[i [I X]]|Z].
 - assert (C:sum n g<=sum n (mark i)).
   { apply mono_sum. intros j J. specialize (H j J). specialize (U i j I J X).
     unfold mark. destruct (Nat.eqb_spec j i);lia. }
   rewrite at_mark,(proj2 (Nat.ltb_lt _ _) I) in C. specialize (B i I);lia.
 - assert (sum n g<=n*0) by (apply upper;intros;rewrite Z by auto;auto). lia.
Qed.
