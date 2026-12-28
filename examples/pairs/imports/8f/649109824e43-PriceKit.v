(* Room A. A public condition and a future output may have different
   precision. Discharge the code price once for any output with exact period q. *)
From Stdlib Require Import Arith PeanoNat ZArith List Lia Bool.
Require PublicCounter ShiftedRow BinaryRows OneLamp.
Import ListNotations.
Open Scope nat_scope.

Definition cap := PublicCounter.pow.
Definition span := ShiftedRow.span_at.
Definition reading k b n := BinaryRows.count n k mod cap b.
Definition shows k b y n := reading k b n=y mod cap b.
Definition tells {T:Type} (g:nat->T) q :=
  forall u v,(forall t,g (u+t)=g (v+t)) <-> u mod q=v mod q.
Definition can {T:Type} (A:nat->Prop) (g:nat->T) c :=
  exists (save:nat->nat) (read:nat->nat->T),
    (forall n,save n<cap c) /\
    forall n,A n -> forall t,read (save n) t=g (n+t).
Definition cost k b d y c := can (shows k b y) (reading k d) c.
Definition glow k b d y c := can (shows k b y) (OneLamp.signal OneLamp.zeroLamp k d) c.
Definition phases (A:nat->Prop) q (xs:list nat) :=
    NoDup xs /\
    (forall n,A n -> In (n mod q) xs) /\
    (forall x,In x xs -> exists n,A n /\ n mod q=x).

Fixpoint rank n (xs:list nat) :=
  match xs with []=>0 | x::ys=>if Nat.eqb n x then 0 else S (rank n ys) end.
Lemma decode n xs : In n xs -> rank n xs<length xs /\ nth (rank n xs) xs 0=n.
Proof.
  induction xs as [|x ys ih];[easy|]. cbn [In rank length].
  destruct (Nat.eqb_spec n x) as [->|D];[intros;split;[lia|reflexivity]|].
  intros [E|H];[lia|]. destruct (ih H) as [I J]. split;[lia|exact J].
Qed.

(* Each possible phase has a representative. Their codes have to
   be distinct. No choice principle is needed for this finite list. *)
Lemma labels (A:nat->Prop) q save
    (valid:forall n m,A n->A m->save n=save m->n mod q=m mod q)
    (xs:list nat) (D:NoDup xs)
    (C:forall x,In x xs->exists n,A n /\ n mod q=x) :
  exists codes:list nat, length codes=length xs /\ NoDup codes /\
    forall a,In a codes->exists n,A n /\ save n=a /\ In (n mod q) xs.
Proof.
  induction D as [|x xs L D ih].
  - exists [];repeat split;[constructor|easy].
  - destruct (C x (or_introl eq_refl)) as (n&H&N).
    destruct (ih ltac:(intros;apply C;now right)) as (ys&Y&U&V).
    exists (save n::ys). split;[simpl;lia|split].
    + constructor;[|exact U]. intro I. destruct (V _ I) as (m&M&E&K).
      apply L. rewrite <-N,<- (valid m n M H E). exact K.
    + intros a [<-|I].
      * exists n. split;[assumption|split;[reflexivity|left;now symmetry]].
      * destruct (V _ I) as (m&M&E&K). exists m. split;[assumption|split;[assumption|now right]].
Qed.

Theorem measure {T:Type} (A:nat->Prop) (g:nat->T) q xs c
   (F:tells g q) (E:phases A q xs) : can A g c <-> length xs<=cap c.
Proof.
  destruct E as [D [R C]]. split.
  - intros (save&read&S0&H).
    assert (valid:forall n m,A n -> A m -> save n=save m -> n mod q=m mod q).
    { intros n m Y Z V. apply F. intro t. rewrite <- (H n Y t),<- (H m Z t),V. reflexivity. }
    destruct (labels A q save valid xs D C) as (codes&J&K&L).
    rewrite <-J,<- (length_seq (cap c) 0). apply NoDup_incl_length;[assumption|].
    intros a I. apply in_seq. destruct (L a I) as (n&_&<-&_). specialize (S0 n);lia.
  - intro L. exists (fun n=>if rank (n mod q) xs <? length xs then rank (n mod q) xs else 0),
       (fun i t=>g (nth i xs 0+t)).
    split.
    + intro n. pose proof (PublicCounter.power c). unfold cap in *.
      destruct (Nat.ltb_spec (rank (n mod q) xs) (length xs));lia.
    + intros n H t. destruct (decode _ _ (R n H)) as [I J].
      rewrite (proj2 (Nat.ltb_lt _ _) I),J.
      apply (proj2 (F (n mod q) n) (Nat.Div0.mod_mod n q)).
Qed.

Lemma glow_period k b (P:0<k) : tells (OneLamp.signal OneLamp.zeroLamp k (S b)) (span k (S b)).
Proof. exact (proj2 (OneLamp.test_iff k b _ P) (OneLamp.zero_on b)). Qed.
Lemma full_period k b (P:0<k) : tells (reading k (S b)) (span k (S b)).
Proof.
  intros u v. split.
  - intro H. apply (proj1 (glow_period k b P u v)).
    intro t. exact (f_equal OneLamp.zeroLamp (H t)).
  - intros H t. unfold reading.
    pose proof (OneLamp.cycle (fun a=>Nat.eqb a (reading k (S b) (u+t))) k (S b) P) as C.
    pose proof (OneLamp.forward _ _ C u v H t) as E.
    change (Nat.eqb (reading k (S b) (u+t)) (reading k (S b) (u+t))=
            Nat.eqb (reading k (S b) (v+t)) (reading k (S b) (u+t))) in E.
    rewrite Nat.eqb_refl in E. symmetry. apply Nat.eqb_eq. symmetry;exact E.
Qed.

Lemma stable k b (P:0<k) n m :
    n mod span k b=m mod span k b -> reading k b n=reading k b m.
Proof.
  intro H. destruct b.
  - unfold reading. change (cap 0) with 1. now rewrite !Nat.mod_1_r.
  - pose proof (proj2 (full_period k b P n m) H 0) as E. now rewrite !Nat.add_0_r in E.
Qed.
Lemma repeat k b (P:0<k) n :
    reading k b (n+span k b)=reading k b n.
Proof.
  apply stable;[exact P|]. replace (n+span k b) with (n+1*span k b) by lia.
  apply Nat.Div0.mod_add.
Qed.
Lemma span_pos k b : 0<span k b.
Proof. apply PublicCounter.power. Qed.
Lemma span_step k b : span k (S b)=span k b+span k b.
Proof. apply ShiftedRow.more. Qed.
Lemma span_normal k a b (L:a<=b) n :
  (n mod span k b) mod span k a=n mod span k a.
Proof.
  destruct (OddArithmetic.big_dvd (Nat.log2 k+a) (Nat.log2 k+b) ltac:(lia)) as [v E].
  change (span k b=v*span k a) in E. rewrite E,Nat.mul_comm,Nat.Div0.mod_mul_r.
  rewrite (Nat.mul_comm (span k a)),Nat.Div0.mod_add. apply Nat.Div0.mod_mod.
Qed.

Definition test k b y n := Nat.eqb (reading k b n) (y mod cap b).
Definition rows k b y := filter (test k b y) (seq 0 (span k b)).
Definition possible k b d y :=
  let high:=Nat.max b d in
  let all:=filter (test k b y) (seq 0 (span k high)) in
  nodup Nat.eq_dec (map (fun n=>n mod span k d) all).

Lemma possible_spec k b d y (P:0<k) :
   phases (shows k b y) (span k d) (possible k b d y).
Proof.
  unfold possible. set (j:=Nat.max b d).
  split;[apply NoDup_nodup|split].
  - intros n H. apply nodup_In,in_map_iff. exists (n mod span k j).
    split;[apply span_normal;unfold j;lia|]. apply filter_In;split.
    + apply in_seq. pose proof (span_pos k j).
      pose proof (Nat.mod_upper_bound n (span k j) ltac:(lia));lia.
    + unfold test. apply Nat.eqb_eq. unfold shows in H.
      rewrite <-H. apply stable;[exact P|]. apply span_normal. unfold j;lia.
  - intros x I. apply nodup_In,in_map_iff in I as (n&E&H).
    apply filter_In in H as [_ T]. unfold test in T;apply Nat.eqb_eq in T. now exists n.
Qed.

Theorem size_test k b d y c (P:0<k) (Q:0<d) :
   cost k b d y c <-> length (possible k b d y)<=cap c.
Proof.
  destruct d;[lia|]. exact (measure _ _ _ _ _ (full_period _ _ P) (possible_spec _ _ _ _ P)).
Qed.
Theorem light_test k b d y c (P:0<k) (Q:0<d) :
   glow k b d y c <-> cost k b d y c.
Proof.
  destruct d;[lia|]. rewrite size_test by lia.
  exact (measure _ _ _ _ _ (glow_period _ _ P) (possible_spec _ _ _ _ P)).
Qed.
Lemma same_length A q xs ys : phases A q xs -> phases A q ys -> length xs=length ys.
Proof.
  intros [X [I J]] [Y [K L]]. apply Nat.le_antisymm;apply NoDup_incl_length;try assumption.
  - intros a V. destruct (J a V) as (n&H&<-). now apply K.
  - intros a V. destruct (L a V) as (n&H&<-). now apply I.
Qed.
Lemma mem k b y n : In n (rows k b y) <-> n<span k b /\ shows k b y n.
Proof. unfold shows,rows,test. rewrite filter_In,in_seq,Nat.eqb_eq. lia. Qed.
Lemma diagonal k b y (P:0<k) : length (possible k b b y)=length (rows k b y).
Proof.
  eapply same_length;[exact (possible_spec _ _ _ _ P)|].
  unfold phases. split;[apply NoDup_filter,seq_NoDup|split].
  - intros n H. apply mem. split;[apply Nat.mod_upper_bound;pose proof (span_pos k b);lia|].
    unfold shows in *. rewrite <- H. apply stable;[assumption|apply Nat.Div0.mod_mod].
  - intros n H. apply mem in H as [L V]. exists n. split;[assumption|now rewrite Nat.mod_small].
Qed.
