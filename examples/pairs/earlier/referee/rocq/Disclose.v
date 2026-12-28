From Stdlib Require Import Arith Bool List Lia.
Require Import Ballots Thumb Causes Reports Price.
Definition agree e d w k x y :=
 forall v, visible d w v -> needed e k x v -> needed e k y v ->
 forall b,(truth k x v b <-> truth k y v b).
Definition together (e:bool) d a b:= a=b \/ (e=false /\ a+b<d).
Lemma flip e d w k x y : agree e d w k x y -> agree e d w k y x.
Proof. intros H v V J I b. symmetry;apply H;auto. Qed.
Lemma clash e d w k s m x y : allowed w k s m x -> allowed w k s m y ->
 level d k (spent x)<level d k (spent y) ->
 (e=true \/ d<=level d k (spent x)+level d k (spent y)) ->
 ~agree e d w k x y.
Proof.
 intros P Q L D. set (r:=level d k (spent y)).
 assert (r<=d) by (unfold r,level;lia).
 set (v:=panel r (d-r) w).
 pose proof (tallies r (d-r) w) as [Y [N [B A]]]. fold v in Y,N,B,A.
 assert (V:visible d w v) by (unfold visible;lia).
 assert (T:truth k y v false).
 { apply (board_cost _ _ _ _ _ _ _ _ Q V). cbn [negb]. unfold r in Y;lia. }
 assert (J:needed e k x v).
 { destruct D as [E|D];[now left|right]. exists true.
   apply (board_cost _ _ _ _ _ _ _ _ P V). cbn [negb]. fold r in D;lia. }
 intro F. pose proof (proj2 (F v V J (or_intror (ex_intro _ false T)) false) T) as E.
 apply (board_cost _ _ _ _ _ _ _ _ P V) in E. cbn [negb] in E. fold r in L;lia.
Qed.
Theorem agree_iff e d w k s m x y : allowed w k s m x -> allowed w k s m y ->
 (agree e d w k x y <-> together e d (level d k (spent x)) (level d k (spent y))).
Proof.
 intros P Q. unfold together. split.
 - intro A. destruct (Nat.lt_trichotomy (level d k (spent x)) (level d k (spent y))) as [L|[L|L]]; [|tauto|].
   + assert (~(e=true \/ d<=level d k (spent x)+level d k (spent y))) by
       (intro T;exact (clash e d w k s m x y P Q L T A)).
     destruct e;[exfalso;apply H;auto|right;split;auto;lia].
   + assert (~(e=true \/ d<=level d k (spent y)+level d k (spent x))) by
       (intro T;exact (clash e d w k s m y x Q P L T (flip _ _ _ _ _ _ A))).
     destruct e;[exfalso;apply H;auto|right;split;auto;lia].
 - intros H v V J I b. rewrite (board_cost _ _ _ _ _ _ _ b P V),(board_cost _ _ _ _ _ _ _ b Q V).
   destruct H as [E|[E L]];[rewrite E;tauto|subst e].
   destruct J as [D|[c C]], I as [T|[u U]];try discriminate.
   apply (board_cost _ _ _ _ _ _ _ _ P V) in C. apply (board_cost _ _ _ _ _ _ _ _ Q V) in U.
   pose proof (tally v). unfold visible in V. destruct b,c,u;cbn [negb] in *;lia.
Qed.
Theorem same_tag e d w k s m a send read x y :
 works e d w k s m a send read -> allowed w k s m x -> allowed w k s m y ->
 send x=send y -> agree e d w k x y.
Proof.
 intros G P Q E v V I J b. rewrite <-(proj2 (G x P) v V I b),E,(proj2 (G y Q) v V J b). tauto.
Qed.

Definition leaks r :=
 forall a send read, works false (2*r) r (2*r) r 0 a send read ->
 forall x y, allowed r (2*r) r 0 x -> allowed r (2*r) r 0 y ->
 send x=send y -> spent x=spent y.
Theorem disclosure r : leaks r.
Proof.
 intros a send read G x y X Y E.
 pose proof (proj1 (agree_iff _ _ _ _ _ _ _ _ X Y) (same_tag _ _ _ _ _ _ _ _ _ _ _ G X Y E)) as T.
 pose proof (limits _ _ _ _ _ X). pose proof (limits _ _ _ _ _ Y).
 unfold high,together,level in *. lia.
Qed.
Theorem without_votes r : price false (2*r) r (2*r) r 0 = r+1.
Proof.
 assert (2*r/2=r) by (rewrite Nat.mul_comm;apply Nat.div_mul;lia).
 unfold price,lo,hi,signal,level,low,high,floorAt.
 destruct (Nat.leb_spec (r-(r+0)) (Nat.min r (2*r)));lia.
Qed.
Theorem contradiction r : price false (2*r) r r r 0 = 1 /\
 price true (2*r) r r r 0 = r+1.
Proof.
 assert (2*r/2=r) by (rewrite Nat.mul_comm;apply Nat.div_mul;lia).
 unfold price,lo,hi,signal,level,low,high,floorAt.
 destruct (Nat.leb_spec (r-(r+0)) (Nat.min r r));lia.
Qed.
Theorem sample : price false 3 2 3 1 1=3 /\ price true 3 2 3 1 1=3.
Proof. split; reflexivity. Qed.
