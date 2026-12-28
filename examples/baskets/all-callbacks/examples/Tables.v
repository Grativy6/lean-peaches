From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames BlindTables SecondPeak OneMoreBit CallSheet.

Definition Bands := list Row.
Fixpoint linesAt (b k:nat) : Bands := match k with
  | 0=>[]
  | S i=>[RootC i;RootD i;Length b i]::linesAt b i end.

Definition ticket (b k x n w hi bits c d:nat) (ls:Bands) (ok:bool) : Prop :=
  Closed b k /\ AtRoot k=(c,d) /\ linesAt b k=ls /\
  different (Book b k) /\ (forall h j,seat (h,j) (Book b k) <-> Callback b h j) /\
  cards (Book b k)=n /\ Baseline b k=w /\ hi=2*w /\
  (forall t,Invoice b k t <-> w<=t /\ t<=hi) /\ (Invoice b k x <-> ok=true) /\
  (forall l,WholeFile b k l <-> n<=l) /\ (forall l,Width b k l <-> bits<=l).

Lemma minimal w bits (bound:(w<?2^bits)=true)
    (prev:((bits=?0) || (2^(bits-1)<=?w))=true) l :
    S w<=2^l <-> bits<=l.
Proof.
  apply Nat.ltb_lt in bound. rewrite orb_true_iff,Nat.eqb_eq,Nat.leb_le in prev.
  split.
  - intro p. destruct (Nat.lt_ge_cases l bits) as [e|e];[|exact e].
    assert (t:2^l<=2^(bits-1)) by (apply Nat.pow_le_mono_r;lia). lia.
  - intro p. assert (2^bits<=2^l) by (apply Nat.pow_le_mono_r;lia). lia.
Qed.

Lemma certify (b k x n w hi bits c d:nat) (ls:Bands) (ok:bool) (cut:nat)
    (next:AtRoot k=(c,d)) (a:(cut<=?c)=true) (z:(b<?2*(cut*cut))=true)
    (g:linesAt b k=ls) (l:Count b k=n) (m:Baseline b k=w) (u:hi=2*w)
    (bound:(w<?2^bits)=true) (prev:((bits=?0) || (2^(bits-1)<=?w))=true)
    (v:((w<=?x) && (x<=?hi))=ok) :
    ticket b k x n w hi bits c d ls ok.
Proof.
  assert (r:RootC k=c) by exact (f_equal left next).
  apply Nat.leb_le in a. apply Nat.ltb_lt in z.
  assert (stop:Closed b k).
  { change (b<2*(RootC k*RootC k)). rewrite r. nia. }
  assert (j:forall t, Invoice b k t <-> w<=t /\ t<=hi).
  { intro t. rewrite u,<-m. exact (joint_law b k t). }
  split;[exact stop|]. split;[exact next|]. split;[exact g|]. split;[apply once_law|].
  split;[intros h h2;exact (everything_law _ _ _ _ stop)|].
  split;[exact (eq_trans (roster_law _ _) l)|]. split;[exact m|]. split;[exact u|].
  split;[exact j|]. split.
  - rewrite (j x),<-v,andb_true_iff,!Nat.leb_le. reflexivity.
  - split.
    + intro y. rewrite <-l. exact (individual_bits_law b k y).
    + intro y. rewrite <-m in bound,prev.
      exact (iff_trans (joint_bits_law b k y) (minimal _ _ bound prev y)).
Qed.

Lemma receipt (b k x:nat) (path:Row)
    (a:total path=Count b k) (d:forallb (fun q=>q<=?1) path=true)
    (f:Bill b k path=x) : inRoll path (Ways b k x).
Proof.
  apply (proj2 (statements_law _ _ _ _)). split;[|exact f].
  apply (proj2 (shapes_law _ _)). split;[exact a|].
  rewrite forallb_forall in d. intros z h. apply Nat.leb_le,d,h.
Qed.
Theorem case_0 : ticket 512 1 42 7 28 56 5 35 49 [[6;8;7]] true.
Proof. exact (certify 512 1 42 7 28 56 5 35 49 [[6;8;7]] true 17 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_0 : inRoll [1;1;0;0;0;0;1] (Ways 512 1 42).
Proof. exact (receipt 512 1 42 [1;1;0;0;0;0;1] eq_refl eq_refl eq_refl). Qed.
Theorem case_1 : ticket 512 1 28 7 28 56 5 35 49 [[6;8;7]] true.
Proof. exact (certify 512 1 28 7 28 56 5 35 49 [[6;8;7]] true 17 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_1 : inRoll [0;0;0;0;0;0;0] (Ways 512 1 28).
Proof. exact (receipt 512 1 28 [0;0;0;0;0;0;0] eq_refl eq_refl eq_refl). Qed.
Theorem case_2 : ticket 512 1 56 7 28 56 5 35 49 [[6;8;7]] true.
Proof. exact (certify 512 1 56 7 28 56 5 35 49 [[6;8;7]] true 17 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_2 : inRoll [1;1;1;1;1;1;1] (Ways 512 1 56).
Proof. exact (receipt 512 1 56 [1;1;1;1;1;1;1] eq_refl eq_refl eq_refl). Qed.
Theorem case_3 : ticket 512 1 57 7 28 56 5 35 49 [[6;8;7]] false.
Proof. exact (certify 512 1 57 7 28 56 5 35 49 [[6;8;7]] false 17 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_4 : ticket 0 0 0 0 0 0 0 6 8 [] true.
Proof. exact (certify 0 0 0 0 0 0 0 6 8 [] true 1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_4 : inRoll [] (Ways 0 0 0).
Proof. exact (receipt 0 0 0 [] eq_refl eq_refl eq_refl). Qed.
Theorem case_5 : ticket 71 0 1 0 0 0 0 6 8 [] false.
Proof. exact (certify 71 0 1 0 0 0 0 6 8 [] false 6 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem case_6 : ticket 72 1 2 1 1 2 1 35 49 [[6;8;1]] true.
Proof. exact (certify 72 1 2 1 1 2 1 35 49 [[6;8;1]] true 7 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_6 : inRoll [1] (Ways 72 1 2).
Proof. exact (receipt 72 1 2 [1] eq_refl eq_refl eq_refl). Qed.
Theorem case_7 : ticket 144 1 4 2 3 6 2 35 49 [[6;8;2]] true.
Proof. exact (certify 144 1 4 2 3 6 2 35 49 [[6;8;2]] true 9 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_7 : inRoll [0;1] (Ways 144 1 4).
Proof. exact (receipt 144 1 4 [0;1] eq_refl eq_refl eq_refl). Qed.
Theorem case_8 : ticket 288 1 17 4 10 20 4 35 49 [[6;8;4]] true.
Proof. exact (certify 288 1 17 4 10 20 4 35 49 [[6;8;4]] true 13 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_8 : inRoll [1;1;0;0] (Ways 288 1 17).
Proof. exact (receipt 288 1 17 [1;1;0;0] eq_refl eq_refl eq_refl). Qed.
Theorem case_9 : ticket 1225 1 169 17 153 306 8 35 49 [[6;8;17]] true.
Proof. exact (certify 1225 1 169 17 153 306 8 35 49 [[6;8;17]] true 25 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_9 : inRoll [0;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0] (Ways 1225 1 169).
Proof. exact (receipt 1225 1 169 [0;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0] eq_refl eq_refl eq_refl). Qed.
Theorem case_10 : ticket 2449 1 600 34 595 1190 10 35 49 [[6;8;34]] true.
Proof. exact (certify 2449 1 600 34 595 1190 10 35 49 [[6;8;34]] true 35 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_10 : inRoll [0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0;0;0;0] (Ways 2449 1 600).
Proof. exact (receipt 2449 1 600 [0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0;0;0;0] eq_refl eq_refl eq_refl). Qed.
Theorem case_11 : ticket 2450 2 600 35 596 1192 10 204 288 [[35;49;1];[6;8;34]] true.
Proof. exact (certify 2450 2 600 35 596 1192 10 204 288 [[35;49;1];[6;8;34]] true 36 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_11 : inRoll [1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0;0] (Ways 2450 2 600).
Proof. exact (receipt 2450 2 600 [1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0;0] eq_refl eq_refl eq_refl). Qed.
Theorem case_12 : ticket 2500 2 1192 35 596 1192 10 204 288 [[35;49;1];[6;8;34]] true.
Proof. exact (certify 2500 2 1192 35 596 1192 10 204 288 [[35;49;1];[6;8;34]] true 36 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_12 : inRoll [1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1] (Ways 2500 2 1192).
Proof. exact (receipt 2500 2 1192 [1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1] eq_refl eq_refl eq_refl). Qed.
Theorem case_13 : ticket 2450 2 595 35 596 1192 10 204 288 [[35;49;1];[6;8;34]] false.
Proof. exact (certify 2450 2 595 35 596 1192 10 204 288 [[35;49;1];[6;8;34]] false 36 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
