From Stdlib Require Import Arith Bool PeanoNat Lia.
Require Import ReadPair.
Local Opaque record.

Definition Live (v:nat->Prop) := exists n,v n.
Definition Knows (v H:nat->Prop) := Live v /\ forall n,v n -> H n.
Definition Learns (v w:nat->Prop) := exists H, Knows w H /\ ~Knows v H.
Definition about (H:nat->Prop) n := H (digit n).
Definition LearnsAbout (v w:nat->Prop) := exists H, Knows w (about H) /\ ~Knows v (about H).
Definition nine n := digit n=9.
Definition one n := digit n=1.

Lemma last d n : 4<=d -> ~record d n.
Proof.
  intro L. induction L;[apply stop|]. intro A. apply IHL,refines;easy.
Qed.
Theorem no_vacuous d H : 4<=d -> ~Knows (record d) H.
Proof. intros K [[n N] _];exact (last d n K N). Qed.
Lemma right_digit n : record 3 n -> nine n.
Proof.
  intro H. apply (refines 2) in H as K.
  rewrite stage3 in H. rewrite stage2 in K.
  change (n mod (289*17)=43) in H. rewrite Nat.Div0.mod_mul_r in H.
  change (n mod (17*17)=52 \/ n mod (17*17)=43) in K.
  assert (E : n mod 289=43) by lia.
  change (n mod (17*17)=43) in E. rewrite Nat.Div0.mod_mul_r in E.
  unfold nine,digit. pose proof (Nat.mod_upper_bound n 17 ltac:(lia));lia.
Qed.
Lemma witnesses : record 2 52 /\ record 2 43 /\ record 3 43 /\ record 2 341.
Proof.
  exact (conj (proj2 (stage2 52) (or_introl eq_refl)) (conj
    (proj2 (stage2 43) (or_intror eq_refl)) (conj (proj2 (stage3 43) eq_refl)
    (proj2 (stage2 341) (or_introl eq_refl))))).
Qed.
Theorem two_stages : Learns (record 1) (record 2) /\ ~LearnsAbout (record 1) (record 2).
Proof.
  destruct witnesses as [L [R _]]. split.
  - exists (record 2). split.
    + split;[exists 43|intros n K];easy.
    + intros [_ C]. pose proof (C 1 (proj2 (stage1 1) (or_introl eq_refl))) as E.
      rewrite stage2 in E. destruct E;discriminate.
  - intros [H [[_ W] N]]. apply N. split;[exists 52;apply refines;easy|].
    intros n K. apply stage1 in K. unfold about,digit. destruct K as [-> | ->].
    + exact (W _ L).
    + exact (W _ R).
Qed.
Theorem resolves : LearnsAbout (record 2) (record 3) /\ Knows (record 3) nine.
Proof.
  destruct witnesses as [L [R [A _]]].
  assert (C : Knows (record 3) nine) by (split;[exists 43;easy|exact right_digit]).
  split;[|easy]. exists (fun d=>d=9). split;[exact C|].
  intros [_ N]. specialize (N 52 L). discriminate.
Qed.

Definition dropped n := record 2 n /\ nine n /\ ~record 3 n.
Definition name t := 43+289*t.
Theorem dropped_iff n : dropped n <->
   exists t, 1<=t<17 /\ n mod 4913=name t.
Proof.
  unfold dropped,nine,digit,name. rewrite stage2,stage3.
  pose proof (Nat.mod_upper_bound n 17 ltac:(lia)).
  pose proof (Nat.mod_upper_bound n 289 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (n/289) 17 ltac:(lia)).
  pose proof (Nat.Div0.mod_mul_r n 17 17) as E.
  pose proof (Nat.Div0.mod_mul_r n 289 17) as F.
  change (n mod 289=n mod 17 + 17*(n/17 mod 17)) in E.
  change (n mod 4913=n mod 289 + 289*(n/289 mod 17)) in F.
  split.
  - intro D. exists (n/289 mod 17);lia.
  - intros [t [I J]];lia.
Qed.
Theorem retry t c : 1<=t<17 -> dropped (name t+4913*c).
Proof.
  intro T. apply dropped_iff. exists t. rewrite Nat.mul_comm,Nat.Div0.mod_add.
  split;[easy|]. apply Nat.mod_small. unfold name;lia.
Qed.
Theorem force d : Knows (record d) nine <-> d=3.
Proof.
  split;[|intros ->;exact (proj2 resolves)].
  intro K. destruct witnesses as [W _].
  destruct (le_dec 4 d) as [H|H];[exfalso;exact (no_vacuous _ _ H K)|].
  destruct (le_dec 3 d);[lia|].
  assert (T : record d 52).
  { destruct d as [|[|[|d]]].
    - exact (refines 0 52 (refines 1 52 W)).
    - exact (refines 1 52 W).
    - exact W.
    - lia. }
  pose proof (proj2 K _ T) as U. discriminate.
Qed.
Definition foreign x := exists n,record 2 n /\ n<>x /\ digit n=digit x.
Theorem twin x : record 2 x -> foreign x.
Proof.
  intro H. exists (x+289). split.
  - apply stage2 in H. apply stage2. replace (x+289) with (x+1*289) by lia.
    now rewrite Nat.Div0.mod_add.
  - split;[lia|]. unfold digit. replace (x+289) with (x+17*17) by lia.
    now rewrite Nat.Div0.mod_add.
Qed.

(* The earlier two digits answer an existence question. The third
   input digit still matters to the test on the actual row. *)
Definition child n := n/289 mod 17.
Definition possible n := exists y,record 3 y /\ y mod 289=n mod 289.
Lemma pack n : n mod 4913=n mod 289+289*child n.
Proof. exact (Nat.Div0.mod_mul_r n 289 17). Qed.
Lemma reduce n : n mod 17=(n mod 289) mod 17.
Proof.
  pose proof (Nat.Div0.mod_mul_r n 17 17) as E.
  change (n mod 289=n mod 17+17*(n/17 mod 17)) in E.
  rewrite E,Nat.mul_comm,Nat.Div0.mod_add,Nat.Div0.mod_mod;easy.
Qed.
Theorem test_any n : record 2 n -> (possible n <-> nine n).
Proof.
  intro R. split.
  - intros [y [Y E]]. pose proof (right_digit y Y) as H. unfold nine,digit in *.
    rewrite (reduce y), E, <-(reduce n) in H;easy.
  - intro N. pose proof (proj1 (stage2 n) R) as A. exists 43;split;[exact (proj1 (proj2 (proj2 witnesses)))|].
    unfold nine,digit in N. rewrite reduce in N. destruct A as [E|E];[rewrite E in N;discriminate|rewrite E;easy].
Qed.
Theorem test_exact n : record 2 n -> (record 3 n <-> nine n /\ child n=0).
Proof.
  intro R. split.
  - intro H. split;[apply right_digit;easy|].
    pose proof (proj1 (stage3 _) H) as E. rewrite pack in E;lia.
  - intros [N C]. pose proof (proj1 (stage2 n) R) as A. apply stage3.
    unfold nine,digit in N. rewrite reduce in N. rewrite pack,C.
    destruct A as [E|E];[rewrite E in N;discriminate|rewrite E;easy].
Qed.

Definition tests (f:nat->nat) :=
  exists g:nat->bool, forall n,record 2 n -> (g (f n)=true <-> record 3 n).
Theorem not_old : ~tests (fun n=>n mod 289).
Proof.
  intros [g G]. destruct witnesses as [_ [R [T _]]].
  assert (U:record 2 332) by exact (proj2 (stage2 332) (or_intror eq_refl)).
  pose proof (proj1 (G 332 U) (proj2 (G 43 R) T)) as F.
  pose proof (proj1 (stage3 _) F) as H. discriminate.
Qed.
Theorem not_new : ~tests child.
Proof.
  intros [g G]. destruct witnesses as [W [R [T _]]].
  pose proof (proj1 (G 52 W) (proj2 (G 43 R) T)) as F.
  pose proof (right_digit _ F);discriminate.
Qed.
