From Stdlib Require Import Arith Bool List Lia.
Require Import Ballots Thumb Causes.

Definition needed (e:bool) k z v := e=true \/ exists b,truth k z v b.
Definition visible d w v := length v=d+w /\ blanks v=w.
Definition works e d w k s m a (send:Tags->nat) (read:nat->Board->bool->bool) :=
 forall z,allowed w k s m z -> send z<a /\
   forall v,visible d w v -> needed e k z v ->
   forall b,(read (send z) v b=true <-> truth k z v b).
Definition can e d w k s m a := exists send read,works e d w k s m a send read.
Definition floorAt (e:bool) d := if e then 0 else d/2.
Definition level d k r := Nat.min d (k-r).
Definition signal e d k r := Nat.max (floorAt e d) (level d k r).
Definition lo e d w k := signal e d k (high w k).
Definition hi e d w k s m := signal e d k (low w s m).
Definition price e d w k s m :=
 if low w s m <=? high w k then hi e d w k s m-lo e d w k+1 else 0.
Definition encode e d w k z := signal e d k (spent z)-lo e d w k.
Definition decode e d w k j v b := votes (negb b) v <=? j+lo e d w k.

Theorem board_cost d w k s m z v b :
 allowed w k s m z -> visible d w v ->
 (truth k z v b <-> votes (negb b) v<=level d k (spent z)).
Proof.
 intros H B. unfold allowed in H. unfold visible in B.
 rewrite truth_iff by lia. pose proof (tally v). unfold level. destruct b;cbn [negb];lia.
Qed.
Theorem collapse e d w k s m z v b :
 allowed w k s m z -> visible d w v -> needed e k z v ->
 (truth k z v b <-> votes (negb b) v<=signal e d k (spent z)).
Proof.
 intros H B P. rewrite (board_cost _ _ _ _ _ _ _ _ H B). unfold signal,floorAt.
 destruct P as [E|[u F]].
 - rewrite E. lia.
 - apply (board_cost _ _ _ _ _ _ _ _ H B) in F.
   pose proof (tally v). unfold visible in B.
   pose proof (Nat.div_mod d 2 ltac:(lia)). pose proof (Nat.mod_upper_bound d 2 ltac:(lia)).
   destruct b,u,e;cbn [negb] in *;lia.
Qed.
Lemma signal_bounds e d w k s m z : allowed w k s m z ->
 lo e d w k<=signal e d k (spent z)<=hi e d w k s m.
Proof.
 intro H. pose proof (limits _ _ _ _ _ H). unfold lo,hi,signal,level. lia.
Qed.
Theorem upper e d w k s m a : price e d w k s m<=a ->
 works e d w k s m a (encode e d w k) (decode e d w k).
Proof.
 intros H z Z. pose proof (limits _ _ _ _ _ Z). pose proof (signal_bounds e d _ _ _ _ _ Z).
 unfold encode. split.
 - unfold price in H. destruct (Nat.leb_spec (low w s m) (high w k));lia.
 - intros v V P b. unfold decode. rewrite Nat.leb_le.
   rewrite (collapse _ _ _ _ _ _ _ _ b Z V P). lia.
Qed.
Definition source w k s m x := prepared w s m (Nat.min (high w k) (k-x)).
Theorem realize e d w k s m x :
 low w s m<=high w k -> lo e d w k<=x -> x<=hi e d w k s m ->
 floorAt e d<hi e d w k s m ->
 allowed w k s m (source w k s m x) /\ level d k (spent (source w k s m x))=x.
Proof.
 unfold lo,hi,signal,level,source. intros H L U P.
 destruct (prepare w k s m (Nat.min (high w k) (k-x)) ltac:(lia) ltac:(lia)) as [A E].
 split;[exact A|]. rewrite E. lia.
Qed.
Theorem different e d w k s m a send read x y :
 works e d w k s m a send read -> low w s m<=high w k ->
 lo e d w k<=x -> x<y -> y<=hi e d w k s m ->
 send (source w k s m x)<>send (source w k s m y).
Proof.
 intros G H L X U. assert (P:floorAt e d<=x) by (unfold lo,signal in L;lia).
 destruct (realize e d w k s m x H L ltac:(lia) ltac:(lia)) as [B T].
 destruct (realize e d w k s m y H ltac:(lia) U ltac:(lia)) as [D A].
 assert (Y:y<=d) by (unfold level in A;lia).
 set (v:=panel y (d-y) w). pose proof (tallies y (d-y) w) as [R [N [J W]]]. fold v in R,N,J,W.
 assert (base:visible d w v) by (unfold visible;lia).
 assert (M:needed e k (source w k s m x) v).
 { destruct e;[left;auto|right;exists true]. apply (board_cost _ _ _ _ _ _ _ _ B base).
   change (d/2<=x) in P. cbn [negb].
   pose proof (Nat.div_mod d 2 ltac:(lia)). pose proof (Nat.mod_upper_bound d 2 ltac:(lia));lia. }
 assert (Q:needed e k (source w k s m y) v).
 { right. exists false. apply (board_cost _ _ _ _ _ _ _ _ D base). cbn [negb]. lia. }
 intro E. pose proof (proj2 (G _ B) v base M false) as Z.
 rewrite E,(proj2 (G _ D) v base Q false) in Z.
 rewrite (board_cost _ _ _ _ _ _ _ _ B base),(board_cost _ _ _ _ _ _ _ _ D base) in Z.
 cbn [negb] in Z. lia.
Qed.
