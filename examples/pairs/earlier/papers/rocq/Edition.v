From Stdlib Require Import Arith Bool Lia.
Require Import Columns Counting.
Definition edition N k : Press :=
 fun j i=> (k<=?i) && (i+k<=?N) && (i mod k=?j).
Lemma edition_iff N k j i :
 edition N k j i=true <-> k<=i /\ i+k<=N /\ i mod k=j.
Proof.
 unfold edition. rewrite !andb_true_iff,!Nat.leb_le,Nat.eqb_eq. tauto.
Qed.
Lemma spaced i j k : i<j -> i mod k=j mod k -> i+k<=j.
Proof.
 intros I H. destruct k; [lia|].
 pose proof (Nat.div_mod i (S k) ltac:(lia)).
 pose proof (Nat.div_mod j (S k) ltac:(lia)).
 destruct (le_lt_dec (j/S k) (i/S k)).
 - pose proof (Nat.mul_le_mono_l _ _ (S k) l). lia.
 - pose proof (Nat.mul_le_mono_l _ _ (S k) l) as L. rewrite Nat.mul_succ_r in L; lia.
Qed.
Theorem printed N k q : valid N k q (edition N k).
Proof.
 intros j _. split.
 - intros i H. apply edition_iff in H. tauto.
 - intros i t I X Y. apply edition_iff in X,Y. apply spaced;lia.
Qed.
Lemma index N k q d z : z<k -> d*k+z<slots N k ->
 (combine (edition N k) q (k+d*k+z)=true <-> z<q).
Proof.
 intros Z L. unfold slots in L.
 assert (E:(k+d*k+z) mod k=z).
 { replace (k+d*k+z) with (z+(d+1)*k) by nia.
   rewrite Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
 rewrite appeared. split.
 - intros [i [I W]]. apply edition_iff in W;lia.
 - intro U. exists z. split;[assumption|apply edition_iff;lia].
Qed.
Lemma stripe N k q d w : w<=k -> d*k+w<=slots N k ->
 marks (combine (edition N k) q) (k+d*k) w=Nat.min w q.
Proof.
 induction w as [|w IH]; [reflexivity|].
 intros L R. cbn [marks].
 rewrite IH by lia. pose proof (index N k q d w ltac:(lia) ltac:(lia)) as key.
 destruct (combine (edition N k) q (k+d*k+w)) eqn:E.
 - pose proof (proj1 key eq_refl). lia.
 - assert (~w<q) by (intro H; apply key in H;discriminate). lia.
Qed.
Theorem exact_count N k q d r : 0<k -> k<=N -> slots N k=d*k+r -> r<k ->
 groups (edition N k) q N=bound d r k q.
Proof.
 intros K L E R.
 assert (full:forall i,i*k<=slots N k ->
   marks (combine (edition N k) q) k (i*k)=i*Nat.min k q).
 { induction i as [|i IH];[reflexivity|].
   rewrite !Nat.mul_succ_l. intro B.
   rewrite cat,IH by lia. rewrite stripe by lia. reflexivity. }
 unfold groups,bound.
 rewrite (compress N k _ (frame _ _ _ _ (printed N k q)) K L), E, cat.
 rewrite full by lia. rewrite stripe by lia. reflexivity.
Qed.
Theorem maximum N k q d r t : 0<k -> k<=N -> slots N k=d*k+r -> r<k ->
 (reach N k q t <-> t<=bound d r k q).
Proof.
 intros K L E R. split.
 - intros [p [H T]]. unfold groups in T.
   rewrite (compress N k _ (frame _ _ _ _ H) K L), E in T.
   pose proof (cap N k q p d r H ltac:(lia)). unfold bound;lia.
 - intro B. exists (edition N k). split;[apply printed|].
   rewrite (exact_count N k q d r K L E R);auto.
Qed.
