From Stdlib Require Import Arith Bool List Lia.
Require Import DeskRoutes Play.
Import ListNotations.
Definition Net:=nat->nat->nat.
Definition Meter:=nat->nat->nat->nat.
Definition Levels:=nat->nat.
Definition fee(p:Net)i j:=p(Nat.min i j)(Nat.max i j).
Definition legal n p i j:=i<=n /\ j<=n /\ i<>j /\ 0<fee p i j.
Inductive Walk(n:nat)(p:Net):nat->nat->Prop:=
 | start:Walk n p 0 0
 | step:forall i j b,Walk n p i b->legal n p i j->Walk n p j(b+fee p i j).
Definition reaches n p b:=exists k,Walk n p n k /\ k<=b.
Definition num (b:bool):=if b then 1 else 0.
Fixpoint before(w:Setting)(i:nat):nat:=match i with
 |0=>0 |S k=>before w k+num(w k)end.
Definition tally i j w:=before w(Nat.max i j)-before w(Nat.min i j).
Definition reading (m:Meter)i j(w:Setting):=m(Nat.min i j)(Nat.max i j)(tally i j w).
Definition menu n p m:Rule:=fun q c=>
 exists i j, legal n p i j /\ c=fee p i j /\ forall w,q w=reading m i j w.
Definition faithful (m:Meter):=forall i j u v,i<j->u<=j-i->v<=j-i->
 m i j u=m i j v->u mod 2=v mod 2.
Definition count:Meter:=fun _ _ u=>u.
Definition crossing:Meter:=fun _ _ u=>u mod 2.
Lemma countGood:faithful count.
Proof. intros i j u v _ _ _ h. unfold count in h;now subst. Qed.
Lemma changeGood:faithful crossing.
Proof. intros i j u v _ _ _ h;exact h. Qed.
Lemma symmFee p i j:fee p i j=fee p j i.
Proof. unfold fee;now rewrite Nat.min_comm,Nat.max_comm. Qed.
Lemma flip n p i j (h:legal n p i j):legal n p j i.
Proof. unfold legal in *. rewrite symmFee. lia. Qed.
Lemma two a:a=2*(a/2)+a mod 2 /\ a mod 2<2.
Proof. split;[apply Nat.div_mod|apply Nat.mod_upper_bound];lia. Qed.
Theorem parity w i:before w i mod 2=num(track w i).
Proof.
 induction i as[|i ih];[reflexivity|].
 cbn [before track]. pose proof(two (before w i)). pose proof(two(before w i+num(w i))).
 destruct(track w i),(w i);cbn [num xorb]in *;lia.
Qed.

Lemma span w i j (h:i<=j):before w i<=before w j /\ before w j<=before w i+(j-i).
Proof.
 induction j as[|j ih].
 - replace i with 0 by lia;lia.
 - destruct(Nat.eq_dec i (S j))as[->|ne];[lia|]. specialize(ih ltac:(lia)).
   cbn [before]. unfold num. destruct(w j);lia.
Qed.
Lemma fits w i j:tally i j w<=Nat.max i j-Nat.min i j.
Proof.
 pose proof(span w(Nat.min i j)(Nat.max i j)ltac:(lia)).
 unfold tally;lia.
Qed.
Lemma carry m i j a b(good:faithful m)(ne:i<>j)(x:track a i=track b i)
 (y:reading m i j a=reading m i j b):track a j=track b j.
Proof.
 pose proof(good (Nat.min i j)(Nat.max i j)_ _ ltac:(lia)(fits a i j)(fits b i j)y)as eq.
 assert(h:before a i mod 2=before b i mod 2)by(now rewrite !parity,x).
 pose proof(two(before a i)). pose proof(two(before b i)).
 pose proof(two(before a j)). pose proof(two(before b j)).
 pose proof(two(tally i j a)). pose proof(two(tally i j b)).
 assert(v:before a j mod 2=before b j mod 2).
 { unfold tally in *. destruct(Nat.le_gt_cases i j)as[u|u].
   - rewrite (Nat.min_l i j u),(Nat.max_r i j u)in *.
     pose proof(span a _ _ u). pose proof(span b _ _ u). lia.
   - assert(z:j<=i)by lia. rewrite (Nat.min_r i j z),(Nat.max_l i j z)in *.
     pose proof(span a _ _ z). pose proof(span b _ _ z). lia. }
 rewrite !parity in v. destruct(track a j),(track b j);cbn [num]in v;congruence.
Qed.
Theorem takePath n p j k m(good:faithful m)(path:Walk n p j k):
 exists l,licensed(menu n p m)l /\ bill l=k /\ distinguishes j l.
Proof.
 induction path as[|i j b path ih h].
 - exists []. split;[intros q bad;contradiction|]. split;[reflexivity|intros w v z;reflexivity].
 - destruct ih as[l [fit [cost read]]].
   exists((reading m i j,fee p i j)::l). split.
   + intros q [<-|inside];[exists i,j;auto|now apply fit].
   + split;[cbn [bill];lia|]. intros a c same.
     apply consAgree in same as[head tail].
     exact(carry _ _ _ _ _ good(proj1(proj2(proj2 h)))(read a c tail)head).
Qed.
Theorem upper n p b m(good:faithful m)(has:reaches n p b):fixed n(menu n p m)b.
Proof.
 destruct has as[k [path cost]]. destruct(takePath _ _ _ _ _ good path)as[l [valid [eq yes]]].
 exists l. split;[assumption|]. split;[lia|assumption].
Qed.
