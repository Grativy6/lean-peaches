From Stdlib Require Import Reals ZArith Psatz List Arith Ring.
Require Import ArrowRadicals ArrowFrame ArrowLabels.
Import ListNotations.
Require Import ArrowCode.
Open Scope nat_scope.

Definition aliases m n :=
  m=n \/ (m<64 /\ n=m+4032) \/ (n<64 /\ m=n+4032) \/
  (m=1349 /\ n=2746) \/ (m=2746 /\ n=1349).

Local Open Scope Z_scope.
Lemma balances A B m n : frame A B -> chosen A B m=chosen A B n ->
    code (fun i => bit m i-bit n i)=empty.
Proof.
  intros F H. rewrite <- !selection in H. apply (inject A B) in H;[|exact F].
  replace (code (fun i => bit m i-bit n i)) with (diff (code (bit m)) (code (bit n)))
    by (apply by_fields;cbv [diff mix times code a0 a5 b0 b5 c0 c5 h2 ha hb];ring).
  rewrite H. destruct (code (bit n)) as [a b c d e f k i j];apply by_fields;
    cbv [diff mix times empty a0 a5 b0 b5 c0 c5 h2 ha hb];ring.
Qed.

Lemma compact (g:nat->Z) (H:code g=empty) (bounds:forall i, -1 <= g i <= 1) :
    g 1%nat = -g 0%nat /\ g 2%nat = g 0%nat /\ g 3%nat = -g 0%nat /\
    g 4%nat = -g 0%nat /\ g 5%nat = -g 0%nat /\ g 7%nat = g 6%nat-2*g 0%nat /\
    g 8%nat = g 6%nat /\ g 9%nat = g 7%nat /\ g 10%nat = g 6%nat /\ g 11%nat = g 7%nat.
Proof.
  pose proof (bounds 6%nat). pose proof (bounds 8%nat). pose proof (bounds 10%nat).
  pose proof (f_equal a0 H) as pa0. cbv [code empty a0] in pa0.
  pose proof (f_equal a5 H) as pa5. cbv [code empty a5] in pa5.
  pose proof (f_equal b0 H) as pb0. cbv [code empty b0] in pb0.
  pose proof (f_equal b5 H) as pb5. cbv [code empty b5] in pb5.
  pose proof (f_equal c0 H) as pc0. cbv [code empty c0] in pc0.
  pose proof (f_equal c5 H) as pc5. cbv [code empty c5] in pc5.
  pose proof (f_equal h2 H) as ph2. cbv [code empty h2] in ph2.
  pose proof (f_equal ha H) as pha. cbv [code empty ha] in pha.
  pose proof (f_equal hb H) as phb. cbv [code empty hb] in phb.
  assert (g 10%nat=3*g 6%nat-2*g 8%nat) by lia.
  assert (g 8%nat=g 6%nat) by lia. repeat split;lia.
Qed.
Lemma difference (g f:nat->Z) k :
    number (fun i=>g i-f i) k=number g k-number f k.
Proof. induction k;cbn [number];[easy|rewrite IHk;ring]. Qed.
Lemma small m i : 0<=bit m i<=1.
Proof. unfold bit;destruct (Nat.testbit m i);cbn;lia. Qed.
Lemma total m n k :
    (forall i,(i<k)%nat -> bit m i-bit n i=1 \/ bit m i-bit n i= -1) ->
    number (bit m) k+number (bit n) k=2^Z.of_nat k-1.
Proof.
  induction k as [|k IH];intro H;[easy|].
  specialize (IH ltac:(intros;apply H;lia)).
  specialize (H k ltac:(lia)).
  assert (E:bit m k+bit n k=1) by (pose proof (small m k);pose proof (small n k);lia).
  cbn [number]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. nia.
Qed.
Lemma classified m n (hm:(m<4096)%nat) (hn:(n<4096)%nat)
    (h:code (fun i => bit m i-bit n i)=empty) : aliases m n.
Proof.
  set (g:=fun i=>bit m i-bit n i) in *.
  assert (bounds:forall i, -1<=g i<=1) by
    (intro i;unfold g;pose proof (small m i);pose proof (small n i);lia).
  destruct (compact g h bounds) as [e1 [e2 [e3 [e4 [e5 [e7 [e8 [e9 [e10 e11]]]]]]]]].
  assert (M:number (bit m) 12 = Z.of_nat m) by (rewrite recover,Nat.mod_small;easy).
  assert (N:number (bit n) 12 = Z.of_nat n) by (rewrite recover,Nat.mod_small;easy).
  assert (E:Z.of_nat m-Z.of_nat n=4032*g 6%nat-5429*g 0%nat).
  { rewrite <-M,<-N,<-difference. fold g. 
    change (0+1*g 0%nat+2*g 1%nat+4*g 2%nat+8*g 3%nat+16*g 4%nat+32*g 5%nat+64*g 6%nat+128*g 7%nat+256*g 8%nat+512*g 9%nat+1024*g 10%nat+2048*g 11%nat =
            4032*g 6%nat-5429*g 0%nat).
    rewrite e11,e10,e9,e8,e7,e5,e4,e3,e2,e1.
    ring. }
  pose proof (bounds 6%nat) as a. pose proof (bounds 7%nat) as b.
  destruct (Z.eq_dec (g 0%nat) 0) as [K|K].
  - assert (g 6%nat=0 \/ g 6%nat=1 \/ g 6%nat= -1) as R by lia.
    destruct R as [R|[R|R]];unfold aliases;lia.
  - assert (W:forall i,(i<12)%nat -> g i=1 \/ g i= -1).
    { intros i hi. do 12 (destruct i as [|i];[lia|]). lia. }
    pose proof (total m n 12 W) as T. rewrite M,N in T.
    change (Z.of_nat m+Z.of_nat n=4095) in T.
    assert (g 6%nat=1 /\ g 0%nat=1 \/ g 6%nat= -1 /\ g 0%nat= -1) as R by lia.
    destruct R as [[R K']|[R K']];unfold aliases;lia.
Qed.

Local Close Scope Z_scope.
Local Open Scope bool_scope.
Definition covers n m := forall i:nat,i<12 -> Nat.testbit m i=true -> Nat.testbit n i=true.
Definition same x y :=
  (Z.eqb (a0 x) (a0 y)) &&
  (Z.eqb (a5 x) (a5 y)) &&
  (Z.eqb (b0 x) (b0 y)) &&
  (Z.eqb (b5 x) (b5 y)) &&
  (Z.eqb (c0 x) (c0 y)) &&
  (Z.eqb (c5 x) (c5 y)) &&
  (Z.eqb (h2 x) (h2 y)) &&
  (Z.eqb (ha x) (ha y)) &&
  (Z.eqb (hb x) (hb y)).
Lemma same_eq x y : same x y=true -> x=y.
Proof. unfold same;rewrite !Bool.andb_true_iff,!Z.eqb_eq;intro;apply by_fields;tauto. Qed.
Lemma supplement m (hm:m<64) :
    code (bit (m+4032))=code (bit m) /\ covers (m+4032) m.
Proof.
  set (ok := fun a =>
    same (code (bit (a+4032))) (code (bit a)) &&
    forallb (fun i => negb (Nat.testbit a i) || Nat.testbit (a+4032) i) (seq 0 12)).
  assert (test:forallb ok (seq 0 64)=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in test.
  specialize (test m ltac:(apply in_seq;lia)).
  unfold ok in test. rewrite Bool.andb_true_iff,forallb_forall in test.
  destruct test as [S T]. split;[apply same_eq;exact S|].
  intros i hi H. specialize (T i ltac:(apply in_seq;lia)). rewrite H in T;exact T.
Qed.
Lemma center_pair : code (bit 1349)=center /\ code (bit 2746)=center.
Proof. vm_compute;split;reflexivity. Qed.
Theorem coincide A B m n (F:frame A B) (hm:m<4096) (hn:n<4096) :
    chosen A B m=chosen A B n <-> aliases m n.
Proof.
  split;[intro H;apply classified;[exact hm|exact hn|exact (balances A B m n F H)]|].
  rewrite <- !selection. destruct center_pair as [x y].
  intros [->|[[h ->]|[[h ->]|[[-> ->]|[-> ->]]]]].
  - reflexivity.
  - rewrite (proj1 (supplement m h));easy.
  - rewrite (proj1 (supplement n h));easy.
  - rewrite x,y;easy.
  - rewrite x,y;easy.
Qed.
Lemma listed m (hm:In m masks) : 0<m /\ m<4032 /\ m<>1349 /\ m<>2746.
Proof.
  assert (T:forallb (fun i => (0 <? i) && (i <? 4032) &&
     negb (i =? 1349) && negb (i =? 2746)) masks=true) by (vm_compute;easy).
  apply forallb_forall with (x:=m) in T;[|exact hm].
  rewrite !Bool.andb_true_iff,!Nat.ltb_lt,!Bool.negb_true_iff,!Nat.eqb_neq in T;tauto.
Qed.
Lemma least A B m n (F:frame A B) (hm:In m masks) (hn:n<4096)
    (e:chosen A B m=chosen A B n) : covers n m.
Proof.
  destruct (listed m hm) as [a [b [c d]]].
  apply (coincide A B m n F ltac:(lia) hn) in e.
  destruct e as [->|[[z ->]|[[x y]|[[x y]|[x y]]]]];try lia.
  - unfold covers;auto.
  - exact (proj2 (supplement m z)).
Qed.

Definition intact lost m := forall i, In i lost -> i<12 -> Nat.testbit m i=false.
Definition available A B lost m :=
  exists n,0<n /\ n<4096 /\ intact lost n /\ chosen A B m=chosen A B n.

Theorem survives A B lost m (F:frame A B) (hm:In m masks) :
    available A B lost m <-> intact lost m.
Proof.
  destruct (listed m hm) as [a [b _]]. split.
  - intros [n [_ [hn [k e]]]] i hi u.
    pose proof (least A B m n F hm hn e i u) as X.
    rewrite (k i hi u) in X. destruct (Nat.testbit m i);[specialize (X eq_refl);easy|easy].
  - intros k;exists m;repeat split;auto;lia.
Qed.
