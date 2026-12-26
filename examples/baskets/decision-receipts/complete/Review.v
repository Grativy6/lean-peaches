From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.
Require Import RunNames LineItems Shortest Withheld Redactions KeepQuotes.

Fixpoint sweep (n:nat) (f:nat->bool) : bool :=
  match n with 0=>true | S k=> andb (sweep k f) (f k) end.
Definition good (t:nat) (d:Menu) (g:View) (i j:nat) :=
  andb (sameN (g i) (g j)) (sweep t (fun x=>orb (d i x) (negb (d j x)))).
Definition bounds (r m:nat) (f:View) := sweep r (fun b=>f b <? m).
Definition backed (t m:nat) (d:Menu) (g:View) (r:nat) (f useSlot:View) :=
  sweep m (fun i=>andb (useSlot i <? r) (good t d g i (f (useSlot i)))).
Definition sparse (t:nat) (d:Menu) (g:View) (r:nat) (f:View) :=
  sweep r (fun i=>sweep r (fun j=>orb (sameN i j) (negb (good t d g (f i) (f j))))).
Definition absent (t:nat) (d:Menu) (g:View) (r:nat) (f:View) (i:nat) :=
  sweep r (fun j=>negb (good t d g i (f j))).

Lemma scanned n f : sweep n f=true <-> forall i,i<n -> f i=true.
Proof.
  induction n as [|n ih];cbn [sweep].
  - split;[intros _ i h;lia|reflexivity].
  - rewrite Bool.andb_true_iff,ih. split.
    + intros [a b] i hi. destruct (Nat.eq_dec i n);[congruence|apply a;lia].
    + intro a. split;[intros;apply a;lia|apply a;lia].
Qed.

Lemma good_iff t d g i j : good t d g i j=true <-> Serves t d g i j.
Proof.
  unfold good,sameN. rewrite Bool.andb_true_iff,Nat.eqb_eq,scanned. split.
  - intros [e a]. split;[assumption|]. intros x hx v. specialize (a _ hx).
    unfold eqB,off in v. rewrite v in a. cbn in a. now apply Bool.negb_true_iff in a.
  - intros [e a]. split;[assumption|]. intros x hx.
    destruct (d i x) eqn:h;[reflexivity|].
    rewrite (a x hx h). reflexivity.
Qed.

Lemma fits r m f (e : bounds r m f=true) : Fits r m f.
Proof. intros b hb. apply Nat.ltb_lt. exact (proj1 (scanned _ _) e b hb). Qed.

Lemma covers t m r d g f p (yes : backed t m d g r f p=true) : Covers t m d g r f.
Proof.
  intros i hi. pose proof (proj1 (scanned _ _) yes i hi) as v.
  apply Bool.andb_true_iff in v. destruct v as [a b].
  exists (p i). split;[apply Nat.ltb_lt;assumption|apply good_iff;assumption].
Qed.

Lemma tight t r d g f (yes : sparse t d g r f=true) : Tight t d g r f.
Proof.
  intros i j hi hj z.
  pose proof (proj1 (scanned _ _) (proj1 (scanned _ _) yes i hi) j hj) as v.
  cbv beta in v. rewrite (proj2 (good_iff _ _ _ _ _) z) in v.
  cbn [negb] in v. rewrite Bool.orb_false_r in v. now apply Nat.eqb_eq.
Qed.

Lemma lost t r d g f i (no : absent t d g r f i=true) :
   forall j,j<r -> ~Serves t d g i (f j).
Proof.
  intros j hj z. pose proof (proj1 (scanned _ _) no j hj) as v.
  cbv beta in v. rewrite (proj2 (good_iff _ _ _ _ _) z) in v. discriminate.
Qed.


Definition quotes0 (i j : nat) : bool := nth j (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition groups0 (i : nat) : nat := nth i [0;0;0;0] 0.
Definition best0 (i : nat) : nat := nth i [0;1;2;3] 0.
Definition chosen0 (i : nat) : nat := nth i [0;1;2] 0.
Definition assign0 (i : nat) : nat := nth i [0;1;2;3] 0.
Theorem claim_0 (h : nat) (hh : 0<h) : both (Smallest 4 h 4 quotes0 groups0 4 best0) (both (Fits 3 4 chosen0) (both (InScope 4 h 4 quotes0 groups0 (Screen 4 quotes0 groups0 3)) (both (Has (addN 4 h) 4 5 (Screen 4 quotes0 groups0 3) (Probe 4 quotes0 3)) (deny (Has (addN 4 h) 3 5 (Pull chosen0 (Screen 4 quotes0 groups0 3)) (Probe 4 quotes0 3)))))).
Proof. assert (best : Smallest 4 h 4 quotes0 groups0 4 best0) by exact (proj2 (KeepQuotes.price_law 4 h 4 quotes0 groups0 4 best0 hh) (conj (fits 4 4 best0 eq_refl) (conj (covers 4 4 4 quotes0 groups0 best0 assign0 eq_refl) (tight 4 4 quotes0 groups0 best0 eq_refl)))).
  split;[exact best|].
  split;[exact (fits 3 4 chosen0 eq_refl)|]. split;[apply screen_law|].
  apply (gap_law 4 h 4 quotes0 groups0 3 chosen0 3 hh ltac:(unfold ltN;lia)).
  exact (lost 4 3 quotes0 groups0 chosen0 3 eq_refl).
Qed.
