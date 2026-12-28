From Stdlib Require Import Arith Bool Lia List.
Require Import Ballots Thumb Causes Reports.
Import ListNotations.

Lemma pigeon n a (c:nat->nat) : (forall i,i<n->c i<a) ->
 (forall i j,i<j -> j<n -> c i<>c j) -> n<=a.
Proof.
 intros B D.
 assert (one:forall k, k<=n -> NoDup (map c (seq 0 k))).
 { intros k K. induction k.
   - constructor.
   - rewrite seq_S,map_app. cbn. rewrite <-(rev_involutive (map c (seq 0 k) ++ [c k])). apply NoDup_rev. rewrite rev_app_distr. cbn.
     constructor.
     + intro I. apply in_rev in I.
       apply in_map_iff in I as [x [E X]]. apply in_seq in X. exact (D x k ltac:(lia) K E).
     + apply NoDup_rev. apply IHk;lia. }
 assert (sub:incl (map c (seq 0 n)) (seq 0 a)).
 { intros x X. apply in_map_iff in X as [i [<- I]]. apply in_seq in I. apply in_seq.
   specialize (B i ltac:(lia));lia. }
 pose proof (NoDup_incl_length (one n ltac:(lia)) sub) as L.
 rewrite length_map,!length_seq in L. assumption.
Qed.

Theorem lower e d w k s m a : can e d w k s m a -> price e d w k s m<=a.
Proof.
 intros [send [read G]]. unfold price. destruct (Nat.leb_spec (low w s m) (high w k)) as [P|P];[|lia].
 assert (B:floorAt e d<=lo e d w k) by (unfold lo,signal;lia).
 destruct (lt_dec (lo e d w k) (hi e d w k s m)) as [H|H].
 - apply pigeon with (c:=fun i=>send (source w k s m (lo e d w k+i))).
   + intros i I. apply (proj1 (G _ (proj1 (realize e d w k s m (lo e d w k+i) P ltac:(lia) ltac:(lia) ltac:(lia))))).
   + intros i j L R. eapply different;[exact G|exact P|lia|lia|lia].
 - pose proof (proj1 (G _ (proj1 (prepare w k s m (high w k) P ltac:(lia)))));lia.
Qed.
Theorem price_iff e d w k s m a :
 can e d w k s m a <-> price e d w k s m<=a.
Proof. split;[apply lower|intro H;exists (encode e d w k),(decode e d w k);now apply upper]. Qed.

Definition knows k z v := k <? Nat.max (votes true v) (votes false v)+spent z.
Theorem one_bit k v z : length z=blanks v -> (exists b,truth k z v b) -> forall b,
 (truth k z v b <-> knows k z v=false \/ majority v=b).
Proof.
 intros E [u H] b. apply truth_iff in H;[|auto]. rewrite truth_iff by auto.
 unfold knows,majority.
 destruct (Nat.ltb_spec k (Nat.max (votes true v) (votes false v)+spent z)),
     (Nat.ltb_spec (votes false v) (votes true v));
    destruct b,u;cbn [negb] in *;intuition (try discriminate;lia).
Qed.
Theorem smallest d w k s m : d+w<5 -> can false d w k s m 2.
Proof.
 intro H. rewrite price_iff.
 unfold price,lo,hi,signal,level,floorAt,low,high.
 pose proof (Nat.div_mod d 2 ltac:(lia)). pose proof (Nat.mod_upper_bound d 2 ltac:(lia)).
 destruct (Nat.leb_spec (w-(s+m)) (Nat.min w k));lia.
Qed.
