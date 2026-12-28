(* Read a word from its low end. A mismatch after d agreements
   finishes at one past the differing digit, so its color is (i+d+1)%2. *)
From Stdlib Require Import Arith PeanoNat Bool List Lia ZArith.
Import ListNotations.
Open Scope nat_scope.

Definition word := nat->bool.
Definition alternate (a:bool) j := if j mod 2=?0 then a else negb a.
Definition mismatch (x w:word) i d :=
  (forall j,j<d -> x (i+j)=w j) /\ x (i+d)<>w d.
Definition color i d := (i+d+1) mod 2.
Definition shows (x w:word) n r :=
   exists i d,i+d<n /\ mismatch x w i d /\ color i d=r.
Definition forces (w:word) n := forall x r,r<2->shows x w n r.
Definition turning (w:word) d := 0<d /\ d mod 2=0 /\
  (forall j,j<d -> w j=alternate (w 0) j) /\ w d<>alternate (w 0) d.

Lemma parity j : j mod 2=0 \/ j mod 2=1.
Proof. pose proof (Nat.mod_upper_bound j 2 ltac:(lia)). lia. Qed.
Lemma even j a : j mod 2=0 -> alternate a j=a.
Proof. intro E. unfold alternate. now rewrite E. Qed.
Lemma odd j a : j mod 2=1 -> alternate a j=negb a.
Proof. intro E. unfold alternate. now rewrite E. Qed.

(* A single alternating challenger forces the earliest repeated bit. *)
Theorem necessary w n : forces w n -> exists d,d+2<=n /\ turning w d.
Proof.
  set (x:=fun i=>alternate (w 0) (i+1)).
  intro H. destruct (H x 0 ltac:(lia)) as [i [d [L [[E D] C]]]].
  unfold color in C. pose proof (Nat.div_mod (i+d+1) 2 ltac:(lia)).
  pose proof (Nat.div_mod i 2 ltac:(lia)). pose proof (Nat.div_mod d 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound d 2 ltac:(lia)). destruct (parity i) as [I|I].
  - assert (T:0<d) by lia. specialize (E _ T).
    unfold x in E. rewrite odd in E by (pose proof (Nat.div_mod (i+0+1) 2 ltac:(lia));pose proof (Nat.mod_upper_bound (i+0+1) 2 ltac:(lia));lia). destruct (w 0);discriminate.
  - assert (R:forall j,x (i+j)=alternate (w 0) j).
    { intro j. pose proof (Nat.div_mod j 2 ltac:(lia)). pose proof (Nat.mod_upper_bound j 2 ltac:(lia)).
      pose proof (Nat.div_mod (i+j+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (i+j+1) 2 ltac:(lia)).
      unfold x,alternate. now replace ((i+j+1) mod 2) with (j mod 2) by lia. }
    rewrite R in D. exists d. split;[lia|].
    split;[destruct (Nat.eq_dec d 0) as [->|F];[exfalso;apply D;easy|lia]|].
    split;[lia|]. split;[intros j J;rewrite <-(R j);symmetry;now apply E|congruence].
Qed.

Lemma compare d (x y:word) :
   (forall j,j<d -> x j=y j) \/ exists j,j<d /\ x j<>y j.
Proof.
  induction d;[left;intros;lia|]. destruct IHd as [T|[j [A B]]].
  - destruct (Bool.bool_dec (x d) (y d)) as [E|E].
    + left. intros j J. destruct (Nat.eq_dec j d);[congruence|apply T;lia].
    + right. exists d;split;[lia|easy].
  - right. exists j;split;[lia|easy].
Qed.

Lemma immediate x w n r i : i<n -> (i+1) mod 2=r -> x i<>w 0 -> shows x w n r.
Proof.
  intros L P D. exists i,0. unfold color,mismatch. rewrite Nat.add_0_r.
  split;[lia|]. split;[split;[intros;lia|exact D]|exact P].
Qed.
Lemma side b j r : b=1-r -> r<2 -> j mod 2=0 -> (b+j+1) mod 2=r.
Proof.
  intros B P J. pose proof (Nat.div_mod j 2 ltac:(lia)).
  pose proof (Nat.div_mod (b+j+1) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (b+j+1) 2 ltac:(lia)). lia.
Qed.

(* Every disagreement with the alternating challenger gives either a
   one-place or a two-place comparison. Complete agreement uses the turn. *)
Theorem sufficient w n d : d+2<=n -> turning w d -> forces w n.
Proof.
  intros N [D [A [P X]]] y r R. set (b:=1-r).
  pose proof (Nat.div_mod d 2 ltac:(lia)) as M.
  assert (L:b<=1) by (unfold b;lia).
  assert (W:w 1=negb (w 0)) by (rewrite P by lia;reflexivity).
  destruct (compare d (fun i=>y (b+i)) (alternate (w 0))) as [H|[i [I H]]].
  - destruct (Bool.bool_dec (y (b+d)) (w 0)) as [Y|Y].
    + exists b,d. split;[lia|]. split.
      * split;[intros j J;rewrite P,H by lia;easy|]. rewrite even in X by lia. congruence.
      * apply side;auto.
    + apply (immediate y w n r (b+d) ltac:(lia) (side b d r eq_refl R A) Y).
  - destruct (parity i) as [E|E].
    + rewrite even in H by lia.
      exact (immediate y w n r (b+i) ltac:(lia) (side b i r eq_refl R E) H).
    + rewrite odd in H by lia.
      assert (F:y (b+i)=w 0) by (destruct (y (b+i)),(w 0);cbn in H;congruence).
      assert (Q:(i+1) mod 2=0).
      { pose proof (Nat.div_mod i 2 ltac:(lia)).
        pose proof (Nat.div_mod (i+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (i+1) 2 ltac:(lia)). lia. }
      pose proof (side b (i+1) r eq_refl R Q) as C. rewrite Nat.add_assoc in C.
      destruct (Bool.bool_dec (y (b+i+1)) (w 0)) as [Y|Y].
      * exists (b+i),1. split;[lia|]. split;[|exact C]. split.
        -- intros j J. replace j with 0 by lia. now rewrite Nat.add_0_r.
        -- rewrite Y,W. destruct (w 0);discriminate.
      * exact (immediate y w n r (b+i+1) ltac:(lia) C Y).
Qed.

Lemma unique w i j : turning w i -> turning w j -> i=j.
Proof.
  intros [_ [_ [U V]]] [_ [_ [H K]]]. destruct (Nat.lt_trichotomy i j) as [A|[A|A]];
  [exfalso;apply V,H| |exfalso;apply K,U];easy.
Qed.
Definition bits x i := Nat.testbit x i.
Definition pattern := bits 58.
Lemma turn4 : turning pattern 4.
Proof.
  split;[lia|]. split;[easy|]. split.
  - intros j J. assert (j=0 \/ j=1 \/ j=2 \/ j=3) by lia.
    destruct H as [->|[->|[->| ->]]];reflexivity.
  - vm_compute;discriminate.
Qed.
Theorem six n : forces pattern n <-> 6<=n.
Proof.
  split.
  - intro T. destruct (necessary _ _ T) as [d [N D]]. pose proof (unique _ _ _ D turn4). lia.
  - intro H. exact (sufficient pattern n 4 H turn4).
Qed.

(* Allow arbitrary reports compatible with the arithmetic observations.
   An unfinished comparison puts no restriction on the reported color. *)
Definition row := nat->nat->Prop.
Definition agree (O:row) n z l :=
  forall i d, i<6 -> i+d<l -> mismatch (bits z) pattern i d ->
    forall r,O (n+i) r <-> (n+i+d+1) mod 2=r.
Definition trace (O:row) := (forall n,41<=n->exists z,z<64 /\ agree O n z 6) /\
   agree O 210 229 8.
Definition ticket z i d :=
  let v := (Z.of_nat (z/2^i)+8390)%Z in
  ((v mod 2^Z.of_nat d =? 0)%Z && negb ((v mod 2^Z.of_nat (S d) =? 0)%Z))%bool.
Definition numerical (O:row) n z l :=
  forall i d,i<6->i+d<l->ticket z i d=true->
    forall r,O (n+i) r <-> (n+i+d+1)mod 2=r.
Definition given (O:row) := (forall n,41<=n->exists z,z<64 /\ numerical O n z 6) /\
   numerical O 210 229 8.
Definition sharp (O:row) :=
  (forall n,41<=n->forall r,r<2->exists i,i<6 /\ O (n+i) r) /\
  (forall i,i<5->O (210+i) 1 /\ ~O (210+i) 0).

Definition ends z i d :=
  (forallb (fun j=>Bool.eqb (bits z (i+j)) (pattern j)) (seq 0 d) &&
   negb (Bool.eqb (bits z (i+d)) (pattern d)))%bool.
Lemma ends_ok z i d : ends z i d=true <-> mismatch (bits z) pattern i d.
Proof.
  unfold ends,mismatch.
  rewrite andb_true_iff,negb_true_iff,Bool.eqb_false_iff,forallb_forall.
  split;intros [A B];split;try easy.
  - intros j J. apply (proj1 (Bool.eqb_true_iff _ _)),A,in_seq;lia.
  - intros j J. apply in_seq in J. apply (proj2 (Bool.eqb_true_iff _ _)),A;lia.
Qed.
Definition valid z := forallb (fun i=>forallb (fun d=>
   Bool.eqb (ticket z i d) (ends z i d)) (seq 0 8)) (seq 0 6).
Lemma all_valid : forallb valid (229::seq 0 64)=true.
Proof. vm_compute; reflexivity. Qed.

Lemma bridge O n z l : (z<64 \/ z=229) -> l<=8 -> numerical O n z l -> agree O n z l.
Proof.
  intros L H K i d I D X. apply (K i d I D).
  pose proof all_valid as A. rewrite forallb_forall in A.
  assert (P:In z (229::seq 0 64)).
  { destruct L;[right;apply in_seq;lia|left;easy]. }
  specialize (A z P). unfold valid in A. rewrite forallb_forall in A.
  specialize (A i ltac:(apply in_seq;lia)). rewrite forallb_forall in A.
  specialize (A d ltac:(apply in_seq;lia)).
  rewrite (proj1 (Bool.eqb_true_iff _ _) A). now apply ends_ok.
Qed.
Theorem read O : given O -> trace O.
Proof.
  intros [T H]. split.
  - intros n L. destruct (T n L) as [z [U V]]. exists z. split;[easy|].
    apply bridge;[lia|lia|easy].
  - apply bridge;[lia|lia|easy].
Qed.
Lemma starts : forall i,i<5 -> exists d,i+d<8 /\ mismatch (bits 229) pattern i d /\ color i d=1.
Proof.
  intros i I. assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4) by lia.
  destruct H as [->|[->|[->|[->| ->]]]];
    [exists 0|exists 3|exists 0|exists 1|exists 2].
  all:split;[lia|split;[apply ends_ok;vm_compute;reflexivity|easy]].
Qed.

Theorem answer O : trace O -> sharp O.
Proof.
  intros [H A]. split.
  - intros n L r R. destruct (H n L) as [z [Z T]].
    pose proof (Nat.mod_upper_bound (n+r) 2 ltac:(lia)) as K.
    destruct (proj2 (six 6) (Nat.le_refl _) (bits z) _ K) as [i [d [I [M C]]]].
    exists i. split;[lia|]. apply (proj2 (T i d ltac:(lia) I M r)).
    unfold color in C. pose proof (Nat.div_mod (i+d+1) 2 ltac:(lia)).
    pose proof (Nat.div_mod (n+r) 2 ltac:(lia)).
    pose proof (Nat.div_mod (n+i+d+1) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (n+i+d+1) 2 ltac:(lia)). lia.
  - intros i L. destruct (starts i L) as [d [D [M C]]].
    specialize (A i d ltac:(lia) D M). rewrite !A. unfold color in C.
    pose proof (Nat.div_mod (i+d+1) 2 ltac:(lia)).
    pose proof (Nat.div_mod (210+i+d+1) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (210+i+d+1) 2 ltac:(lia)). lia.
Qed.
