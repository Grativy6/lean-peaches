From Stdlib Require Import List Arith PeanoNat Bool Lia ZArith.
Require PublicCounter.
Module P := PublicCounter.
Import ListNotations.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition Suffix := (nat*nat)%type.
Definition Menu := list Suffix.
Definition everyMenu (f:Menu->Prop) := forall s, NoDup s -> f s.
Definition six : Menu := [(4,15);(6,23);(10,134);(10,410);(10,453);(11,836)].
Definition lengthOf (s:Menu) := length s.
Definition fits (e:Suffix) n := n mod 2^(fst e) = snd e.
Definition zeroAt n := (P.row n 8 mod 512 = 0)%Z.
Definition covers (s:Menu) := forall n,zeroAt n <-> exists e, In e s /\ fits e n.
Definition positions := length (filter (fun n=>Z.eqb (P.row n 8 mod 512) 0) (seq 0 2048)).

Definition SixLaw : Prop :=
both (eqN (lengthOf six) 6) (covers six)
.

Definition LeastLaw : Prop :=
everyMenu (fun s => implies (covers s) (leN 6 (lengthOf s)))
.

Definition CountLaw : Prop :=
eqN positions 167
.

(* Translate the earlier Pascal bank by nine zero columns so its final
   slot holds the seven-swap counter. *)
Definition bank (n k:nat) := P.row n (k-9).
Lemma linear : P.linear bank.
Proof.
  split.
  - intro n. apply P.row0.
  - intros n k le. unfold bank. destruct (Nat.lt_ge_cases k 9).
    + replace (S k-9) with 0 by lia. replace (k-9) with 0 by lia. rewrite !P.row0. reflexivity.
    + replace (S k-9) with (S (k-9)) by lia. reflexivity.
Qed.
Definition step b := P.pow (3+b).
Lemma depth b : step b >= 8.
Proof. change (2^(3+b)>=2^3). apply Nat.pow_le_mono_r; lia. Qed.
Lemma doubles b : step (S b)=step b+step b.
Proof.
  unfold step,P.pow. replace (3+S b) with (S (3+b)) by lia.
  rewrite Nat.pow_succ_r'. ring.
Qed.
Definition gap b n k := (bank (n+step b)%nat k-bank n k)%Z.
Lemma simple b : P.linear (gap b).
Proof.
  split.
  - intro n. unfold gap. rewrite !(proj1 linear). reflexivity.
  - intros n k l. unfold gap. replace (S n+step b) with (S (n+step b)) by lia.
    rewrite !(proj2 linear _ k l). ring.
Qed.

Lemma multiples b : P.multiples (gap b) (P.unit (S b)).
Proof.
  induction b;intros n k l.
  - destruct (P.hop bank 1%Z linear ltac:(intros i j _;exists (bank i j);ring) 3 n k l) as [q e].
    assert (zero:bank n (k-P.pow 3)=0%Z).
    { unfold bank. replace (k-P.pow 3-9) with 0 by (change (0=k-8-9);lia). apply P.row0. }
    rewrite zero, Z.sub_0_r in e. exists q. exact e.
  - destruct (P.hop _ _ (simple b) IHb (3+b) n k l) as [q h].
    fold (step b) in h.
    assert (zero:gap b n (k-step b)=0%Z).
    { unfold gap,bank. replace (k-step b-9) with 0 by (pose proof (depth b);lia).
      rewrite !P.row0. reflexivity. }
    rewrite zero in h. destruct (IHb n k l) as [p e].
    exists (p+q)%Z. unfold gap in *.
    rewrite (P.unit_step (S b)),doubles,Nat.add_assoc. nia.
Qed.

Lemma period n : zeroAt (n+2048) <-> zeroAt n.
Proof.
  destruct (multiples 8 n 17 ltac:(lia)) as [q eq].
  change (P.row (n+2048)%nat 8-P.row n 8=q*512)%Z in eq.
  unfold zeroAt. replace (P.row (n+2048) 8) with (P.row n 8%nat+q*512)%Z by lia.
  now rewrite Z.mod_add by lia.
Qed.

Record State := mk { t1:Z; t2:Z; t3:Z; t4:Z; t5:Z; t6:Z; t7:Z; t8:Z }.
Definition start := mk 1 1 1 1 1 1 1 1.
Definition advance s := mk (t1 s) (t2 s+t1 s)%Z (t3 s+t2 s)%Z (t4 s+t3 s)%Z (t5 s+t4 s)%Z (t6 s+t5 s)%Z (t7 s+t6 s)%Z (t8 s+t7 s)%Z.
Definition atRow n := mk (P.row n 1) (P.row n 2) (P.row n 3) (P.row n 4) (P.row n 5) (P.row n 6) (P.row n 7) (P.row n 8).
Fixpoint sequence count (s:State) :=
 match count with
 | 0 => []
 | S d=>Z.eqb (t8 s mod 512) 0 :: sequence d (advance s)
 end.
Definition present i := Z.eqb (P.row i 8 mod 512) 0.
Lemma generated count n : sequence count (atRow n)=map present (seq n count).
Proof.
  revert n. induction count; [reflexivity|]. intro n.
  change (present n::sequence count (advance (atRow n))=
          present n::map present (seq (S n) count)).
  rewrite <-IHcount. unfold advance,atRow. cbn [t1 t2 t3 t4 t5 t6 t7 t8].
  replace (P.row (S n) 1) with (P.row n 1) by now rewrite !P.row1. reflexivity.
Qed.

Definition matches (a:Suffix) n := (n mod 2^(fst a) =? snd a).
Definition tag n := existsb (fun a=>matches a n) six.
Lemma members n : tag n=true <-> exists a,In a six /\ fits a n.
Proof.
  unfold tag. rewrite existsb_exists. unfold matches, fits.
  setoid_rewrite Nat.eqb_eq. reflexivity.
Qed.

Lemma table : sequence 2048 start = map tag (seq 0 2048).
Proof. vm_compute;reflexivity. Qed.

Lemma checked : map present (seq 0 2048) = map tag (seq 0 2048).
Proof. rewrite <-generated. exact table. Qed.

Lemma small q : q<2048 -> (zeroAt q <-> tag q=true).
Proof.
  intro l. assert (mem:In q (seq 0 2048)) by (apply in_seq;lia).
  assert (equal : forall xs, map present xs=map tag xs -> In q xs -> present q=tag q).
  { intros xs. induction xs; [easy|]. intros e [<-|there]; injection e; auto. }
  pose proof (equal _ checked mem) as h.
  unfold present in h. rewrite <-h,Z.eqb_eq. reflexivity.
Qed.

Lemma shift_tag n : tag (n+2048) = tag n.
Proof.
  assert (per:forall a, In a six -> matches a (n+2048)=matches a n).
  { intros [d x] mem. unfold matches. cbn [fst snd].
    assert (div:Nat.divide (2^d) 2048).
    { assert (rd:d<=11).
      { unfold six in mem. cbn [In] in mem. destruct mem as [e|[e|[e|[e|[e|[e|[]]]]]]];inversion e;lia. }
      replace 2048 with (2^11) by reflexivity.
      pose proof (Nat.pow_add_r 2 (11-d) d) as p. exists (2^(11-d)).
      rewrite <-p. f_equal. lia. }
    destruct div as [k v]. rewrite v,Nat.Div0.mod_add. reflexivity. }
  unfold tag. induction six as [|e s ih]; [reflexivity|].
  cbn [existsb]. rewrite per by now left.
  rewrite ih; [reflexivity|]. intros;apply per;now right.
Qed.

Lemma whole n : zeroAt n <-> tag n=true.
Proof.
  induction n using lt_wf_ind. destruct (Nat.lt_ge_cases n 2048) as [l|h];[now apply small|].
  replace n with (n-2048+2048) by lia. rewrite period,shift_tag. apply H. lia.
Qed.
Theorem six_law : SixLaw.
Proof.
  split; [reflexivity|]. intro n. rewrite whole;apply members.
Qed.

Lemma number xs :
 length (filter present xs) = length (filter (fun v:bool=>v) (map present xs)).
Proof. induction xs; [reflexivity|]. cbn [map filter]. destruct (present a);cbn [length]; auto. Qed.
Theorem count_law : CountLaw.
Proof.
  unfold CountLaw,eqN,positions. fold present. rewrite number,checked. vm_compute;reflexivity.
Qed.

Definition reps := [15;23;134;410;453;836].
Definition miss n := if n=?15 then 7 else if n=?23 then 55 else
                     if n=?836 then 1860 else n+512.

Lemma reps_live : forallb tag reps=true /\ forallb (fun i=>negb (tag (miss i))) reps=true.
Proof. vm_compute;auto. Qed.

Definition conflict k x y :=
 if (x=?y) then true else
 if (x mod 2^k =? y mod 2^k) then
    (x mod 2^k =? (miss x) mod 2^k) || (y mod 2^k =? (miss y) mod 2^k)
 else true.
Lemma conflicts : forallb (fun k=>forallb (fun x=>forallb (conflict k x) reps) reps) (seq 0 11)=true.
Proof. vm_compute; reflexivity. Qed.

Lemma apart s d r x y : covers s -> In (d,r) s ->
 In x reps -> In y reps -> fits (d,r) x -> fits (d,r) y -> x=y.
Proof.
  intros correct mem ix iy ax ay. unfold fits in ax,ay. cbn [fst snd] in *.
  assert (avoid : forall i, In i reps -> (miss i) mod 2^d <> r).
  { intros i yes eq.
    pose proof (proj2 reps_live) as neg. rewrite forallb_forall in neg.
    pose proof (neg _ yes) as no. cbn beta in no.
    assert (live:zeroAt (miss i)) by (apply (proj2 (correct _));now exists (d,r)).
    apply whole in live. rewrite live in no;discriminate. }
  destruct (Nat.le_gt_cases 11 d) as [hi|lo].
  - assert (big:forall k,In k reps -> k<2^d).
    { intros k h. pose proof (Nat.pow_le_mono_r 2 11 d ltac:(lia) hi) as top.
      change (2048<=2^d) in top. unfold reps in h. cbn [In] in h. lia. }
    rewrite Nat.mod_small in ax by auto. rewrite Nat.mod_small in ay by auto. congruence.
  - pose proof conflicts as all. apply forallb_forall with (x:=d) in all; [|apply in_seq;lia].
    apply forallb_forall with (x:=x) in all;[|assumption].
    apply forallb_forall with (x:=y) in all;[|assumption].
    unfold conflict in all. destruct (Nat.eqb_spec x y);[assumption|].
    rewrite ax,ay,Nat.eqb_refl in all. apply Bool.orb_true_iff in all as [u|u];
      apply Nat.eqb_eq in u; exfalso.
    + apply (avoid x ix); now symmetry.
    + apply (avoid y iy); now symmetry.
Qed.

Lemma inject s : covers s -> forall xs, NoDup xs -> incl xs reps ->
 exists ys:list Suffix, NoDup ys /\ incl ys s /\ length ys=length xs /\
   forall a, In a ys -> exists x, In x xs /\ fits a x.
Proof.
  intros ok xs nd. induction nd as [|x xs free nd ih]; intro sub.
  - exists []. repeat split; [constructor|intros z never;contradiction|intros a never;contradiction].
  - assert (tail:incl xs reps) by (intros a h; apply sub;now right).
    destruct (ih tail) as [ys [uniq [inside [len_ past]]]].
    assert (hit:In x reps) by (apply sub;now left).
    assert (live:zeroAt x).
    { apply whole. pose proof (proj1 reps_live) as all. now apply forallb_forall with (x:=x) in all. }
    destruct (proj1 (ok x) live) as [[d r] [mem good]].
    exists ((d,r)::ys). split.
    + constructor; [|exact uniq]. intro seen.
      destruct (past _ seen) as [y [atY matchesY]].
      pose proof (apart _ _ _ _ _ ok mem hit (tail _ atY) good matchesY).
      subst y; contradiction.
    + split.
      * intros a [<-|ay]; auto.
      * split;[cbn;auto|]. intros a [<-|ay].
        -- exists x. split; [now left|assumption].
        -- destruct (past _ ay) as [y [i f]]. exists y. split;[now right|assumption].
Qed.

Theorem least_law : LeastLaw.
Proof.
  intros s _ ok. assert (nd:NoDup reps).
  { unfold reps. repeat constructor; cbn [In];lia. }
  destruct (inject _ ok reps nd (incl_refl _)) as [t [u [v [l _]]]].
  pose proof (NoDup_incl_length u v) as ge. rewrite l in ge. exact ge.
Qed.
