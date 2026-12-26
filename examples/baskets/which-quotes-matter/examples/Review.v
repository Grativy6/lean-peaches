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


Definition quotes0 (i j : nat) : bool := nth j (nth i [[true;false];[false;true];[true;true];[true;false]] []) false.
Definition groups0 (i : nat) : nat := nth i [0;0;0;0] 0.
Definition best0 (i : nat) : nat := nth i [0;1] 0.
Definition chosen0 (i : nat) : nat := nth i [0;1] 0.
Definition assign0 (i : nat) : nat := nth i [0;1;0;0] 0.
Definition choice0 (i : nat) : nat := nth i [0;1;0;0] 0.
Theorem claim_0 (h : nat) (hh : 0<h) : both (Smallest 2 h 4 quotes0 groups0 2 best0) (Smallest 2 h 4 quotes0 groups0 2 chosen0).
Proof. assert (best : Smallest 2 h 4 quotes0 groups0 2 best0) by exact (proj2 (KeepQuotes.price_law 2 h 4 quotes0 groups0 2 best0 hh) (conj (fits 2 4 best0 eq_refl) (conj (covers 2 4 2 quotes0 groups0 best0 assign0 eq_refl) (tight 2 2 quotes0 groups0 best0 eq_refl)))).
  split;[exact best|].
  exact (proj2 (KeepQuotes.price_law 2 h 4 quotes0 groups0 2 chosen0 hh) (conj (fits 2 4 chosen0 eq_refl) (conj (covers 2 4 2 quotes0 groups0 chosen0 choice0 eq_refl) (tight 2 2 quotes0 groups0 chosen0 eq_refl)))).
Qed.

Definition quotes1 (i j : nat) : bool := nth j (nth i [[true;false];[false;true];[true;true];[true;false]] []) false.
Definition groups1 (i : nat) : nat := nth i [0;0;0;1] 0.
Definition best1 (i : nat) : nat := nth i [0;1;3] 0.
Definition chosen1 (i : nat) : nat := nth i [0;1] 0.
Definition assign1 (i : nat) : nat := nth i [0;1;0;2] 0.
Theorem claim_1 (h : nat) (hh : 0<h) : both (Smallest 2 h 4 quotes1 groups1 3 best1) (both (Fits 2 4 chosen1) (both (InScope 2 h 4 quotes1 groups1 (Screen 2 quotes1 groups1 3)) (both (Has (addN 2 h) 4 3 (Screen 2 quotes1 groups1 3) (Probe 2 quotes1 3)) (deny (Has (addN 2 h) 2 3 (Pull chosen1 (Screen 2 quotes1 groups1 3)) (Probe 2 quotes1 3)))))).
Proof. assert (best : Smallest 2 h 4 quotes1 groups1 3 best1) by exact (proj2 (KeepQuotes.price_law 2 h 4 quotes1 groups1 3 best1 hh) (conj (fits 3 4 best1 eq_refl) (conj (covers 2 4 3 quotes1 groups1 best1 assign1 eq_refl) (tight 2 3 quotes1 groups1 best1 eq_refl)))).
  split;[exact best|].
  split;[exact (fits 2 4 chosen1 eq_refl)|]. split;[apply screen_law|].
  apply (gap_law 2 h 4 quotes1 groups1 2 chosen1 3 hh ltac:(unfold ltN;lia)).
  exact (lost 2 2 quotes1 groups1 chosen1 3 eq_refl).
Qed.

Definition quotes2 (i j : nat) : bool := nth j (nth i [[true;false];[false;true];[true;true];[true;false]] []) false.
Definition groups2 (i : nat) : nat := nth i [0;0;0;0] 0.
Definition best2 (i : nat) : nat := nth i [0;1] 0.
Definition chosen2 (i : nat) : nat := nth i [1;3] 0.
Definition assign2 (i : nat) : nat := nth i [0;1;0;0] 0.
Definition choice2 (i : nat) : nat := nth i [1;0;0;1] 0.
Theorem claim_2 (h : nat) (hh : 0<h) : both (Smallest 2 h 4 quotes2 groups2 2 best2) (Smallest 2 h 4 quotes2 groups2 2 chosen2).
Proof. assert (best : Smallest 2 h 4 quotes2 groups2 2 best2) by exact (proj2 (KeepQuotes.price_law 2 h 4 quotes2 groups2 2 best2 hh) (conj (fits 2 4 best2 eq_refl) (conj (covers 2 4 2 quotes2 groups2 best2 assign2 eq_refl) (tight 2 2 quotes2 groups2 best2 eq_refl)))).
  split;[exact best|].
  exact (proj2 (KeepQuotes.price_law 2 h 4 quotes2 groups2 2 chosen2 hh) (conj (fits 2 4 chosen2 eq_refl) (conj (covers 2 4 2 quotes2 groups2 chosen2 choice2 eq_refl) (tight 2 2 quotes2 groups2 chosen2 eq_refl)))).
Qed.

Definition quotes3 (i j : nat) : bool := nth j (nth i [[true;false];[false;true];[true;true];[true;false]] []) false.
Definition groups3 (i : nat) : nat := nth i [0;0;0;0] 0.
Definition best3 (i : nat) : nat := nth i [0;1] 0.
Definition chosen3 (i : nat) : nat := nth i [2;3;1] 0.
Definition assign3 (i : nat) : nat := nth i [0;1;0;0] 0.
Definition choice3 (i : nat) : nat := nth i [1;2;0;1] 0.
Theorem claim_3 (h : nat) (hh : 0<h) : both (Smallest 2 h 4 quotes3 groups3 2 best3) (both (Sound 2 h 4 quotes3 groups3 3 chosen3) (deny (Smallest 2 h 4 quotes3 groups3 3 chosen3))).
Proof. assert (best : Smallest 2 h 4 quotes3 groups3 2 best3) by exact (proj2 (KeepQuotes.price_law 2 h 4 quotes3 groups3 2 best3 hh) (conj (fits 2 4 best3 eq_refl) (conj (covers 2 4 2 quotes3 groups3 best3 assign3 eq_refl) (tight 2 2 quotes3 groups3 best3 eq_refl)))).
  split;[exact best|].
  split;[apply (proj2 (KeepQuotes.exact_law 2 h 4 quotes3 groups3 3 chosen3 hh))|].
  - exact (conj (fits 3 4 chosen3 eq_refl) (covers 2 4 3 quotes3 groups3 chosen3 choice3 eq_refl)).
  - intros [_ b]. pose proof (b 2 best3 (proj1 best)) as size. unfold leN in size. lia.
Qed.

Definition quotes4 (i j : nat) : bool := nth j (nth i [[true;false];[false;true];[true;true];[true;false]] []) false.
Definition groups4 (i : nat) : nat := nth i [0;0;0;0] 0.
Definition best4 (i : nat) : nat := nth i [0;1] 0.
Definition chosen4 (i : nat) : nat := nth i [1;2] 0.
Definition assign4 (i : nat) : nat := nth i [0;1;0;0] 0.
Theorem claim_4 (h : nat) (hh : 0<h) : both (Smallest 2 h 4 quotes4 groups4 2 best4) (both (Fits 2 4 chosen4) (both (InScope 2 h 4 quotes4 groups4 (Screen 2 quotes4 groups4 0)) (both (Has (addN 2 h) 4 3 (Screen 2 quotes4 groups4 0) (Probe 2 quotes4 0)) (deny (Has (addN 2 h) 2 3 (Pull chosen4 (Screen 2 quotes4 groups4 0)) (Probe 2 quotes4 0)))))).
Proof. assert (best : Smallest 2 h 4 quotes4 groups4 2 best4) by exact (proj2 (KeepQuotes.price_law 2 h 4 quotes4 groups4 2 best4 hh) (conj (fits 2 4 best4 eq_refl) (conj (covers 2 4 2 quotes4 groups4 best4 assign4 eq_refl) (tight 2 2 quotes4 groups4 best4 eq_refl)))).
  split;[exact best|].
  split;[exact (fits 2 4 chosen4 eq_refl)|]. split;[apply screen_law|].
  apply (gap_law 2 h 4 quotes4 groups4 2 chosen4 0 hh ltac:(unfold ltN;lia)).
  exact (lost 2 2 quotes4 groups4 chosen4 0 eq_refl).
Qed.

Definition quotes5 (i j : nat) : bool := nth j (nth i [[true;false];[false;true];[true;true];[true;false]] []) false.
Definition groups5 (i : nat) : nat := nth i [0;0;0;0] 0.
Definition best5 (i : nat) : nat := nth i [0;1] 0.
Definition chosen5 (i : nat) : nat := nth i [] 0.
Definition assign5 (i : nat) : nat := nth i [0;1;0;0] 0.
Theorem claim_5 (h : nat) (hh : 0<h) : both (Smallest 2 h 4 quotes5 groups5 2 best5) (both (Fits 0 4 chosen5) (both (InScope 2 h 4 quotes5 groups5 (Screen 2 quotes5 groups5 0)) (both (Has (addN 2 h) 4 3 (Screen 2 quotes5 groups5 0) (Probe 2 quotes5 0)) (deny (Has (addN 2 h) 0 3 (Pull chosen5 (Screen 2 quotes5 groups5 0)) (Probe 2 quotes5 0)))))).
Proof. assert (best : Smallest 2 h 4 quotes5 groups5 2 best5) by exact (proj2 (KeepQuotes.price_law 2 h 4 quotes5 groups5 2 best5 hh) (conj (fits 2 4 best5 eq_refl) (conj (covers 2 4 2 quotes5 groups5 best5 assign5 eq_refl) (tight 2 2 quotes5 groups5 best5 eq_refl)))).
  split;[exact best|].
  split;[exact (fits 0 4 chosen5 eq_refl)|]. split;[apply screen_law|].
  apply (gap_law 2 h 4 quotes5 groups5 0 chosen5 0 hh ltac:(unfold ltN;lia)).
  exact (lost 2 0 quotes5 groups5 chosen5 0 eq_refl).
Qed.

Definition quotes6 (i j : nat) : bool := nth j (nth i [] []) false.
Definition groups6 (i : nat) : nat := nth i [] 0.
Definition best6 (i : nat) : nat := nth i [] 0.
Definition chosen6 (i : nat) : nat := nth i [] 0.
Definition assign6 (i : nat) : nat := nth i [] 0.
Definition choice6 (i : nat) : nat := nth i [] 0.
Theorem claim_6 (h : nat) (hh : 0<h) : both (Smallest 0 h 0 quotes6 groups6 0 best6) (Smallest 0 h 0 quotes6 groups6 0 chosen6).
Proof. assert (best : Smallest 0 h 0 quotes6 groups6 0 best6) by exact (proj2 (KeepQuotes.price_law 0 h 0 quotes6 groups6 0 best6 hh) (conj (fits 0 0 best6 eq_refl) (conj (covers 0 0 0 quotes6 groups6 best6 assign6 eq_refl) (tight 0 0 quotes6 groups6 best6 eq_refl)))).
  split;[exact best|].
  exact (proj2 (KeepQuotes.price_law 0 h 0 quotes6 groups6 0 chosen6 hh) (conj (fits 0 0 chosen6 eq_refl) (conj (covers 0 0 0 quotes6 groups6 chosen6 choice6 eq_refl) (tight 0 0 quotes6 groups6 chosen6 eq_refl)))).
Qed.

Definition quotes7 (i j : nat) : bool := nth j (nth i [[];[]] []) false.
Definition groups7 (i : nat) : nat := nth i [0;0] 0.
Definition best7 (i : nat) : nat := nth i [0] 0.
Definition chosen7 (i : nat) : nat := nth i [0] 0.
Definition assign7 (i : nat) : nat := nth i [0;0] 0.
Definition choice7 (i : nat) : nat := nth i [0;0] 0.
Theorem claim_7 (h : nat) (hh : 0<h) : both (Smallest 0 h 2 quotes7 groups7 1 best7) (Smallest 0 h 2 quotes7 groups7 1 chosen7).
Proof. assert (best : Smallest 0 h 2 quotes7 groups7 1 best7) by exact (proj2 (KeepQuotes.price_law 0 h 2 quotes7 groups7 1 best7 hh) (conj (fits 1 2 best7 eq_refl) (conj (covers 0 2 1 quotes7 groups7 best7 assign7 eq_refl) (tight 0 1 quotes7 groups7 best7 eq_refl)))).
  split;[exact best|].
  exact (proj2 (KeepQuotes.price_law 0 h 2 quotes7 groups7 1 chosen7 hh) (conj (fits 1 2 chosen7 eq_refl) (conj (covers 0 2 1 quotes7 groups7 chosen7 choice7 eq_refl) (tight 0 1 quotes7 groups7 chosen7 eq_refl)))).
Qed.

Definition quotes8 (i j : nat) : bool := nth j (nth i [[];[]] []) false.
Definition groups8 (i : nat) : nat := nth i [0;1] 0.
Definition best8 (i : nat) : nat := nth i [0;1] 0.
Definition chosen8 (i : nat) : nat := nth i [0] 0.
Definition assign8 (i : nat) : nat := nth i [0;1] 0.
Theorem claim_8 (h : nat) (hh : 0<h) : both (Smallest 0 h 2 quotes8 groups8 2 best8) (both (Fits 1 2 chosen8) (both (InScope 0 h 2 quotes8 groups8 (Screen 0 quotes8 groups8 1)) (both (Has (addN 0 h) 2 1 (Screen 0 quotes8 groups8 1) (Probe 0 quotes8 1)) (deny (Has (addN 0 h) 1 1 (Pull chosen8 (Screen 0 quotes8 groups8 1)) (Probe 0 quotes8 1)))))).
Proof. assert (best : Smallest 0 h 2 quotes8 groups8 2 best8) by exact (proj2 (KeepQuotes.price_law 0 h 2 quotes8 groups8 2 best8 hh) (conj (fits 2 2 best8 eq_refl) (conj (covers 0 2 2 quotes8 groups8 best8 assign8 eq_refl) (tight 0 2 quotes8 groups8 best8 eq_refl)))).
  split;[exact best|].
  split;[exact (fits 1 2 chosen8 eq_refl)|]. split;[apply screen_law|].
  apply (gap_law 0 h 2 quotes8 groups8 1 chosen8 1 hh ltac:(unfold ltN;lia)).
  exact (lost 0 1 quotes8 groups8 chosen8 1 eq_refl).
Qed.

Definition quotes9 (i j : nat) : bool := nth j (nth i [[true;false;false];[false;true;false];[true;true;true];[false;false;true];[false;true;true];[true;false;false]] []) false.
Definition groups9 (i : nat) : nat := nth i [0;0;0;0;1;2] 0.
Definition best9 (i : nat) : nat := nth i [0;1;3;4;5] 0.
Definition chosen9 (i : nat) : nat := nth i [0;1;3;4;5] 0.
Definition assign9 (i : nat) : nat := nth i [0;1;0;2;3;4] 0.
Definition choice9 (i : nat) : nat := nth i [0;1;0;2;3;4] 0.
Theorem claim_9 (h : nat) (hh : 0<h) : both (Smallest 3 h 6 quotes9 groups9 5 best9) (Smallest 3 h 6 quotes9 groups9 5 chosen9).
Proof. assert (best : Smallest 3 h 6 quotes9 groups9 5 best9) by exact (proj2 (KeepQuotes.price_law 3 h 6 quotes9 groups9 5 best9 hh) (conj (fits 5 6 best9 eq_refl) (conj (covers 3 6 5 quotes9 groups9 best9 assign9 eq_refl) (tight 3 5 quotes9 groups9 best9 eq_refl)))).
  split;[exact best|].
  exact (proj2 (KeepQuotes.price_law 3 h 6 quotes9 groups9 5 chosen9 hh) (conj (fits 5 6 chosen9 eq_refl) (conj (covers 3 6 5 quotes9 groups9 chosen9 choice9 eq_refl) (tight 3 5 quotes9 groups9 chosen9 eq_refl)))).
Qed.

Definition quotes10 (i j : nat) : bool := nth j (nth i [[true;false];[false;true];[true;true];[true;false]] []) false.
Definition groups10 (i : nat) : nat := nth i [0;1;2;3] 0.
Definition best10 (i : nat) : nat := nth i [0;1;2;3] 0.
Definition chosen10 (i : nat) : nat := nth i [0;1;2;3] 0.
Definition assign10 (i : nat) : nat := nth i [0;1;2;3] 0.
Definition choice10 (i : nat) : nat := nth i [0;1;2;3] 0.
Theorem claim_10 (h : nat) (hh : 0<h) : both (Smallest 2 h 4 quotes10 groups10 4 best10) (Smallest 2 h 4 quotes10 groups10 4 chosen10).
Proof. assert (best : Smallest 2 h 4 quotes10 groups10 4 best10) by exact (proj2 (KeepQuotes.price_law 2 h 4 quotes10 groups10 4 best10 hh) (conj (fits 4 4 best10 eq_refl) (conj (covers 2 4 4 quotes10 groups10 best10 assign10 eq_refl) (tight 2 4 quotes10 groups10 best10 eq_refl)))).
  split;[exact best|].
  exact (proj2 (KeepQuotes.price_law 2 h 4 quotes10 groups10 4 chosen10 hh) (conj (fits 4 4 chosen10 eq_refl) (conj (covers 2 4 4 quotes10 groups10 chosen10 choice10 eq_refl) (tight 2 4 quotes10 groups10 chosen10 eq_refl)))).
Qed.

Definition quotes11 (i j : nat) : bool := nth j (nth i [[true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]] []) false.
Definition groups11 (i : nat) : nat := nth i [0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0] 0.
Definition best11 (i : nat) : nat := nth i [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition chosen11 (i : nat) : nat := nth i [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition assign11 (i : nat) : nat := nth i [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition choice11 (i : nat) : nat := nth i [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Theorem claim_11 (h : nat) (hh : 0<h) : both (Smallest 17 h 17 quotes11 groups11 17 best11) (Smallest 17 h 17 quotes11 groups11 17 chosen11).
Proof. assert (best : Smallest 17 h 17 quotes11 groups11 17 best11) by exact (proj2 (KeepQuotes.price_law 17 h 17 quotes11 groups11 17 best11 hh) (conj (fits 17 17 best11 eq_refl) (conj (covers 17 17 17 quotes11 groups11 best11 assign11 eq_refl) (tight 17 17 quotes11 groups11 best11 eq_refl)))).
  split;[exact best|].
  exact (proj2 (KeepQuotes.price_law 17 h 17 quotes11 groups11 17 chosen11 hh) (conj (fits 17 17 chosen11 eq_refl) (conj (covers 17 17 17 quotes11 groups11 chosen11 choice11 eq_refl) (tight 17 17 quotes11 groups11 chosen11 eq_refl)))).
Qed.
