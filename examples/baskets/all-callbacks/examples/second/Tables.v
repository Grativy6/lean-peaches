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
Theorem case_0 : ticket 2450 2 600 35 596 1192 10 204 288 [[35;49;1];[6;8;34]] true.
Proof. exact (certify 2450 2 600 35 596 1192 10 204 288 [[35;49;1];[6;8;34]] true 36 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem possible_0 : inRoll [1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0;0] (Ways 2450 2 600).
Proof. exact (receipt 2450 2 600 [1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0;0] eq_refl eq_refl eq_refl). Qed.
