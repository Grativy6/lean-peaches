From Stdlib Require Import Arith List Bool Lia.
Require Import Arrows.
Definition home n e:=forall i,i<=n->exists p q,Route e i 0 p q /\ p<=q+n.
Fixpoint mass n(h:Label):nat:=match n with
 |0=>0 | S k=>mass k h+h k end.
Definition changeAt(h:Label)i v:Label:=fun j=>if i=?j then v else h j.

Lemma drop n i v h(hi:i<n)(lt:v<h i):mass n(changeAt h i v)<mass n h.
Proof.
 induction n as[|n ih];[lia|]. cbn [mass].
 destruct(Nat.eq_dec i n)as[->|atOther].
 - assert(older:forall k,k<=n->mass k(changeAt h n v)=mass k h).
   { induction k as[|k step];intro u;[reflexivity|].
     cbn [mass]. rewrite step by lia. unfold changeAt.
     destruct(Nat.eqb_spec n k);[lia|reflexivity]. }
   rewrite (older n ltac:(lia)). unfold changeAt. rewrite Nat.eqb_refl;lia.
 - specialize(ih ltac:(lia)). unfold changeAt in *. destruct(Nat.eqb_spec i n);[lia|lia].
Qed.

Lemma descend n e h x y p q(valid:legal n e)(back:home n e)(achieved:exactAt n e h)
 (first:h 0<=n)(a:In(x,(y,(p,q)))e)(lower:h x+p<h y+q):
 impossible e \/ exists z,exactAt n e z /\ z 0<=n /\ mass(S n)z<mass(S n)h.
Proof.
 destruct(valid _ _ _ _ a)as[hx hy]. destruct(achieved x hx)as[c [d [path eq]]].
 pose proof(add _ _ _ _ _ _ _ _ path a)as step.
 destruct(Nat.lt_ge_cases(h x+p)q)as[under|ok].
 - destruct(back y hy)as[u [w [ret cheap]]]. left. exists 0,(c+p+u),(d+q+w).
   split;[exact(join _ _ _ _ _ _ _ _ step ret)|lia].
 - set(v:=h x+p-q). assert(lt:v<h y)by(unfold v;lia).
   right. exists(changeAt h y v). split.
   + intros i hi. unfold changeAt. destruct(Nat.eqb_spec y i)as[<-|ne].
     * exists(c+p),(d+q). split;[assumption|unfold v;lia].
     * now apply achieved.
   + split.
     * unfold changeAt. destruct(Nat.eqb_spec y 0);[subst;lia|assumption].
     * apply drop;lia.
Qed.

Theorem solve n e h(valid:legal n e)(back:home n e)(init:exactAt n e h)(cap:h 0<=n):
 impossible e \/ exists z,optimal n e z.
Proof.
 remember(mass(S n)h)as fuel eqn:bound.
 revert h init cap bound. induction fuel as[m ih]using lt_wf_ind. intros h init cap bound.
 destruct(detect e h)as[done|[x [y [p [q [a below]]]]]].
 - destruct(init 0 ltac:(lia))as[p [q [l cost]]]. pose proof(debit _ _ _ _ _ _ done l).
   right. exists h. split;[lia|now split].
 - destruct(descend _ _ _ _ _ _ _ valid back init cap a below)as[bad|[z [real [cheap less]]]].
   + now left.
   + exact(ih (mass(S n)z)ltac:(lia) z real cheap eq_refl).
Qed.
