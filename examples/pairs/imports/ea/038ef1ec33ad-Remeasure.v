From Stdlib Require Import Arith Ring Lia Setoid.
Require Import Evaluation Images.

Definition mag p d a := p^d + p^(d+1)*a.
Lemma scale k s : s<k -> forall p a,p^s * mag p (k-1-s) a = mag p (k-1) a /\
  p^s*p^(k-1-s)=p^(k-1).
Proof.
 intros h p a. unfold mag.
 rewrite Nat.mul_add_distr_l,Nat.mul_assoc,<- !Nat.pow_add_r.
 replace (s+(k-1-s)) with (k-1) by lia.
 replace (s+(k-1-s+1)) with (k-1+1) by lia. auto.
Qed.

Section Proof.
Context {p:nat} (X:Frame p).
Local Abbreviation A := (src p X).
Local Abbreviation R := (tgt p X).
Local Abbreviation E := (ev p X).
Local Abbreviation Z := (z p X).
Local Abbreviation P := (num R p).
Local Abbreviation T := (power R P).
Local Infix "+@" := (add R) (at level 50).
Local Infix "*@" := (mul R) (at level 40).
Local Infix "-@" := (sub R) (at level 50).
Add Ring target : (laws R).
Add Ring source : (laws A).

Lemma nat_add a b : num R (a+b)=num R a +@ num R b.
Proof.
 induction a as [|a ih];cbn [Nat.add num];[ring|rewrite ih;ring].
Qed.
Lemma nat_mul a b : num R (a*b)=num R a *@ num R b.
Proof.
 induction a as [|a ih];cbn [Nat.mul num];[ring|rewrite nat_add,ih;ring].
Qed.
Lemma nat_pow a : num R (p^a)=T a.
Proof.
 induction a as [|a ih]; [cbn [Nat.pow power num];ring|].
 rewrite Nat.pow_succ_r',nat_mul,ih. auto.
Qed.
Lemma sum_pow a b : T (a+b)=T a *@ T b.
Proof.
 induction a as [|a ih];cbn [Nat.add power];[ring|rewrite ih;ring].
Qed.

Definition raw r d (c:nat->nat) t y :=
  exists a b,(forall i,i<r -> E i a +@ num R (mag p d (c i)) *@ E i b=zero R) /\
             E r a +@ t *@ E r b=y.
Definition same r d c :=
  forall y,raw r d c (T d) y <-> raw r d c (neg R (T d)) y.
Definition possible k b s c :=
  exists r,r<=k /\ r<=b /\ ~same r (k-1-s) c.

Lemma adjust r d : r<=d+1 -> forall c,exists v,
  (forall i,num R (mag p d (c i))=values X r d v i) /\
  forall t y,raw r d c t y <-> sees X r d v t y.
Proof.
 intros le c. pose (v:=fun i=>T (d+1-r) *@ num R (c i)).
 assert (eq:forall i,num R (mag p d (c i))=values X r d v i).
 { intro i. unfold mag,values,v. rewrite nat_add,nat_mul,!nat_pow.
   replace (T (d+1)) with (T r *@ T (d+1-r))
     by (rewrite <-sum_pow; f_equal;lia).
   ring. }
 exists v. split; [exact eq|]. intros t y. unfold raw,sees.
 split;intros [a [b [h m]]]; exists a,b;split;try assumption;intros i q;
   specialize (h i q);[rewrite eq in h|rewrite eq];auto.
Qed.

Lemma detect : twoUnit X -> forall r d,r<=d+1 -> forall c,(same r d c <-> r<=d).
Proof.
 intros u r d le c. destruct (adjust r d le c) as [v [_ eq]]. split.
 - intro h. destruct (le_dec r d);[auto|]. specialize (h (T d)).
   rewrite !eq in h. rewrite (positive_image X r d v (T d)),(negative_image X u r d v (T d)),Nat.min_r in h by lia.
   replace r with (S d) in h by lia. exfalso. apply (distinct X d).
   apply h. exists (one R). ring.
 - intros h y. rewrite !eq,(positive_image X r d v y),(negative_image X u r d v y),Nat.min_l by assumption. tauto.
Qed.

Lemma trade : twoUnit X -> forall k s,s<k -> forall b c,
   (possible k b s c <-> k<=s+b).
Proof.
 intros u k s h b c. split.
 - intros [r [a [f no]]]. destruct (le_dec k (s+b));[auto|exfalso].
   apply no. apply (detect u);lia.
 - intro paid. exists (k-s). split;[lia|]. split;[lia|].
   rewrite (detect u) by lia. lia.
Qed.
End Proof.

Lemma control (Y:Frame 2) r d : r<=d+1 -> forall c,same Y r d c.
Proof.
 intros le c y. destruct (adjust Y r d le c) as [v [_ eq]].
 rewrite !eq,(positive_image Y r d v y),(binary Y r d v y),Nat.min_l by assumption. tauto.
Qed.
Lemma no_pair (Y:Frame 2) k s c : ~possible Y k 1 s c.
Proof. intros [r [_ [a b]]]. apply b. apply control. lia. Qed.
