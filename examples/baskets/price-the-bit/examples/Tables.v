From Stdlib Require Import Arith Bool Lia List.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit.

Definition checkedBand (h m c p:nat) :=
  (Crown m c p<=?h) && (h<?Crown m (c+1) p).
Definition checkRoots (h j c d:nat) :=
  if j<?h then checkedBand h (h-j) c 0 &&
    (if h=?j+(h-j)/2*2 then checkedBand h ((h-j)/2) d 1 else true) else true.

Definition ticket (h j gap c d x y:nat) (sx ty:bool) : Prop :=
  Brackets h j c d /\ h-j=gap /\
  (forall m, Feasible h j m <-> (sx=true /\ m=x) \/ (ty=true /\ m=y)) /\
  (Tie h j <-> sx=true /\ ty=true) /\
  (Tie h j -> forall r s v, Fits r s v h j ->
      (Twin v=false <-> timesAll r=x) /\ (Twin v=true <-> timesAll r=y)).

Lemma check_bands h j c d (b:checkRoots h j c d=true) : Brackets h j c d.
Proof.
  intro ok. change (j<h) in ok. unfold checkRoots in b.
  apply Nat.ltb_lt in ok. rewrite ok in b. apply andb_true_iff in b. destruct b as [a z].
  unfold checkedBand in a. rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt in a.
  split.
  - unfold Band. rewrite Nat.add_1_r in a. exact a.
  - intro e. change (h=j+(h-j)/2*2) in e. apply Nat.eqb_eq in e.
    rewrite e in z. unfold checkedBand in z. rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt in z.
    rewrite Nat.add_1_r in z. exact z.
Qed.

Lemma certify (h j gap c d x y:nat) (sx ty:bool)
    (b:checkRoots h j c d=true) (g:h-j=gap)
    (a:SquareOK h j c=sx) (e:TriangleOK h j d=ty)
    (i:(if sx then gap else 0)=x) (k:(if ty then gap/2 else 0)=y) :
    ticket h j gap c d x y sx ty.
Proof.
  pose proof (check_bands _ _ _ _ b) as z.
  assert (t:Tie h j <-> sx=true /\ ty=true).
  { rewrite <-a,<-e. exact (ask_law _ _ _ _ z). }
  split;[exact z|]. split;[exact g|]. split.
  - intro m. pose proof (report_law _ _ _ _ m z) as w. unfold iffP in w. rewrite w.
    unfold Allows,either,both,eqB,eqN,lit,ratio,two,Delta,minus.
    rewrite a,e,g,<-i,<-k. destruct sx,ty;cbn;intuition discriminate.
  - split;[exact t|]. intros p r s v f. destruct (proj1 t p) as [sa sb].
    rewrite sa in i. rewrite sb in k. rewrite <-i,<-k,<-g.
    exact (direction_law h j r s v p f).
Qed.
Theorem case_0 : ticket 288 280 8 6 8 8 4 true true.
Proof. exact (certify 288 280 8 6 8 8 4 true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_1 : ticket 72 70 2 6 8 2 1 true true.
Proof. exact (certify 72 70 2 6 8 2 1 true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_2 : ticket 2450 2448 2 35 49 2 1 true true.
Proof. exact (certify 2450 2448 2 35 49 2 1 true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_3 : ticket 36 35 1 6 0 1 0 true false.
Proof. exact (certify 36 35 1 6 0 1 0 true false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_4 : ticket 81 72 9 3 0 9 0 true false.
Proof. exact (certify 81 72 9 3 0 9 0 true false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_5 : ticket 60 54 6 3 4 0 3 false true.
Proof. exact (certify 60 54 6 3 4 0 3 false true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_6 : ticket 16 0 16 1 1 0 8 false true.
Proof. exact (certify 16 0 16 1 1 0 8 false true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_7 : ticket 17 0 17 1 0 0 0 false false.
Proof. exact (certify 17 0 17 1 0 0 0 false false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_8 : ticket 73 70 3 4 0 0 0 false false.
Proof. exact (certify 73 70 3 4 0 0 0 false false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_9 : ticket 8 8 0 0 0 0 0 false false.
Proof. exact (certify 8 8 0 0 0 0 0 false false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_10 : ticket 8 9 0 0 0 0 0 false false.
Proof. exact (certify 8 9 0 0 0 0 0 false false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_11 : ticket 0 0 0 0 0 0 0 false false.
Proof. exact (certify 0 0 0 0 0 0 0 false false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_12 : ticket 6 4 2 1 2 0 1 false true.
Proof. exact (certify 6 4 2 1 2 0 1 false true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_13 : ticket 2500 2499 1 50 0 1 0 true false.
Proof. exact (certify 2500 2499 1 50 0 1 0 true false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_14 : ticket 2500 2498 2 35 49 0 0 false false.
Proof. exact (certify 2500 2498 2 35 49 0 0 false false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
