(* The hidden bits come first, least significant bit first. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import VoteOverlap Paths Middle LampDesk PriceFour Combined.
Import ListNotations.

Definition fourList := [3;5;6;7;9;10;11;12;13;14;17;18;19;20;21;22;24;25;26;29;30;33;34;35;36;37;38;40;41;42;45;46;48;49;50;53;54;57;58;61;62].
Definition fiveList := [1;3;5;6;7;9;10;11;12;13;14;17;18;19;20;21;22;24;25;26;28;30;33;34;35;36;37;38;40;41;42;44;46;48;49;50;52;54;56;58;60;62].
Fixpoint unpack k (a:nat) : mask :=
  match k with 0=>[] | S j=>Nat.odd a::unpack j (Nat.div2 a) end.
Definition key h q (x:mask) := wt (skipn h x) mod q.
Definition accepts h (x:mask) :=
  (wt x=?1) || ((wt x=?2) && ((h=?2) || negb (hd false x))).
Definition data h q (bits:list nat) :=
  let first:=fun i=>unpack 6 (nth i bits 0) in
  Make first (key h q) (fun j i=>negb (j=?key h q (first i)) || accepts h (first i)).

Definition check n p :=
  forallb (fun i=> (0<?wt (first p i)) &&
    forallb (fun j=> (i=?j) || negb (inclB (first p j) (first p i)) ||
      (negb (reply p i) && ask p (pick p (first p i)) j)) (seq 0 n)) (seq 0 n).

Lemma converse x y : length x=length y -> below x y -> inclB x y=true.
Proof.
  revert y. induction x as [|a x IH];intros [|b y] L H;try easy.
  cbn [inclB]. apply andb_true_iff. split.
  - specialize (H 0). destruct a,b;easy || exact (H eq_refl).
  - apply IH;[cbn in L;lia|intro i;exact (H (S i))].
Qed.
Lemma width a d : length (unpack d a)=d.
Proof. revert a. induction d;intro a;[easy|cbn;rewrite IHd;easy]. Qed.
Lemma pass m n h q bits : check m (data h q bits)=true -> 0<q -> n<=m -> together n h q.
Proof.
  intros E P K. set (p:=data h q bits). exists p. split.
  2: { unfold reads. intros x y N. change (key h q x=key h q y). unfold key. rewrite N;easy. }
  assert (W : forall i,length (first p i)=6) by (intro i;apply width).
  split;[auto|]. split;[intro x;change (key h q x<q);apply Nat.mod_upper_bound;lia|].
  unfold check in E. rewrite forallb_forall in E.
  apply sufficient. split.
  - intros i I. specialize (E i ltac:(apply in_seq;lia)).
    rewrite andb_true_iff,Nat.ltb_lt in E. left. apply nonempty;exact (proj1 E).
  - intros i j I J ne L. specialize (E i ltac:(apply in_seq;lia)).
    rewrite andb_true_iff,forallb_forall in E. destruct E as [_ E].
    specialize (E j ltac:(apply in_seq;lia)). fold p in E.
    rewrite (converse _ _ ((eq_trans (W j) (eq_sym (W i)))) L) in E.
    rewrite !orb_true_iff,andb_true_iff,negb_true_iff,Nat.eqb_eq in E.
    rewrite negb_true_iff in E. intuition discriminate.
Qed.

Lemma verified4 : check 41 (data 2 3 fourList)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified5 : check 42 (data 1 3 fiveList)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified2 : check 41 (data 1 2 fiveList)=true.
Proof. vm_compute. reflexivity. Qed.

Theorem exact4 n : room n 2 <-> n<=41.
Proof. split;[apply limit|intro H;exists 3;apply (pass 41 n 2 3 fourList verified4);lia]. Qed.
Theorem exact5 n : room n 1 <-> n<=42.
Proof. split;[apply five|intro H;exists 3;apply (pass 42 n 1 3 fiveList verified5);lia]. Qed.
Theorem joint n : together n 1 2 <-> n<=41.
Proof. split;[apply budget|apply (pass 41 n 1 2 fiveList verified2);lia]. Qed.

Lemma relax n h q k b :
  together n h q -> k<=h -> q<=b -> together n k b.
Proof.
  intros [p [[W [B C]] R]] H K. exists p. split.
  - split;[easy|]. split;[intro x;specialize (B x);lia|easy].
  - intros x y E. apply R. replace h with (h-k+k) by lia. rewrite <-!skipn_skipn,E;easy.
Qed.
Lemma any n q : together n 0 q <-> allows n 6 q.
Proof.
  split;[intros [p [P R]];exists p;easy|].
  intros [p P]. exists p. split;[easy|]. intros x y L. cbn in L. congruence.
Qed.
Theorem frontier h q : together 42 h q <-> (h=0 /\ 2<=q) \/ (h=1 /\ 3<=q).
Proof.
  split.
  - intro H. destruct h as [|[|h]].
    + destruct (le_dec q 1);[|lia].
      pose proof (relax _ _ _ 0 1 H ltac:(lia) l) as V.
      rewrite any,capacity in V by lia. change (42<=35) in V;lia.
    + destruct (le_dec q 2);[|lia].
      pose proof (relax _ _ _ 1 2 H ltac:(lia) l) as V. apply budget in V;lia.
    + assert (R : room 42 2) by (exists q;apply (relax _ _ _ 2 q H);lia).
      apply limit in R. lia.
  - intros [[-> Q]|[-> Q]].
    + apply (relax 42 0 2 0 q);try lia. rewrite any,capacity by lia. change (42<=50);lia.
    + apply (relax 42 1 3 1 q);try lia. apply (pass 42 42 1 3 fiveList verified5);lia.
Qed.
