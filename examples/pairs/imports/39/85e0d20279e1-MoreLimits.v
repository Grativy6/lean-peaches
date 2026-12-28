(* Extend the seven limits by every positive power-of-two value, including 1. *)
From Stdlib Require Import List Arith Bool Lia ZArith PeanoNat.
Require Import OrbitCounts SignalTable ExchangeRule Hint Lost Repeater ShortClock TwoWires Dyadic.
Local Opaque OrbitCounts.seen.
Open Scope nat_scope.
Definition roster k := seven k \/ exists m,k=2^m.
Definition expanded m :=
  exists (f:nat->nat) (g:nat->nat->nat->nat->nat),
    (forall b,f b<m) /\ forall k,roster k -> forall b j,
    g k (seen k b) (f b) j=seen k (b+j).
Definition Address := nat->nat.
Definition Word := nat->nat->nat.
Definition solves (h:Address) (f:Word) :=
  exists g:nat->nat->nat->nat,forall k,roster k -> forall b j,
    g (seen k b) (f (h k) b) j=seen k (b+j).
Definition design a m (h:Address) (f:Word) :=
  (forall k,h k<a) /\ (forall c b,f c b<m) /\ solves h f.
Definition price a m := exists h f,design a m h f.
Definition cycle a m p := exists h f,design a m h f /\ forall c b,f c (b+p)=f c b.

Definition radix (x:Z) := Z.eqb (2^Z.log2 x) x.
Definition isPow n := radix (Z.of_nat n).
Lemma powers i : isPow (2^i)=true.
Proof. unfold isPow,radix. rewrite Nat2Z.inj_pow,Z.log2_pow2 by lia. apply Z.eqb_refl. Qed.
Lemma outside k : seven k -> isPow k=false.
Proof.
  unfold seven,keys. cbn [In].
  intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|F]]]]]]];try contradiction;vm_compute;reflexivity.
Qed.

Theorem expanded_iff m : expanded m <-> 3<=m.
Proof.
  split.
  - intros [f [g [B G]]]. apply width. exists f. split;[easy|].
    exists g. intros k K b j. exact (G k (or_introl K) b j).
  - intro L. destruct shared_works as [g G].
    exists (fun b=>b mod 3),(fun k n x j=>if isPow k then n else g k n x j).
    split;[intro b;pose proof (Nat.mod_upper_bound b 3 ltac:(lia));lia|].
    intros k [K|[i ->]] b j.
    + rewrite (outside _ K). exact (G k K b j).
    + rewrite powers,!uniform. easy.
Qed.

Lemma schedule : answers hidden (use guide three).
Proof.
  apply good.
  - vm_compute;reflexivity.
  - intros b _ _. change (three true b<>three false 1).
    unfold three. pose proof (Nat.mod_upper_bound b 8 ltac:(lia)).
    remember (b mod 8) as i.
    do 8 (destruct i as [|i];[vm_compute;discriminate|]). lia.
Qed.
Lemma free : forallb (fun x=>negb (radix (level x)) ||
    ((snd x <? cut (fst x)) && negb (three (guide (fst x)) (snd x) =? 0))) records=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reserved k b : seven k -> isPow (seen k b)=true -> three (guide k) b<>0.
Proof.
  intros K L. pose proof free as F. rewrite forallb_forall in F.
  specialize (F (stop (k,b)) (proj2 (member (stop (k,b))) (conj K (Nat.le_min_r b (cut k))))).
  unfold isPow in L. rewrite (knows _ _ K) in L. rewrite L in F. cbn [orb negb] in F.
  rewrite andb_true_iff,Nat.ltb_lt,negb_true_iff,Nat.eqb_neq in F.
  rewrite (reset (k,b) (proj1 F)) in F. exact (proj2 F).
Qed.

Definition group k := if isPow k then 2 else if guide k then 1 else 0.
Definition dial c b := if c=?2 then 0 else three (c=?1) b.
Lemma pattern k b : seven k -> dial (group k) b=three (guide k) b.
Proof. intro K. unfold dial,group. rewrite outside by easy. destruct (guide k);easy. Qed.
Theorem reach : design 3 3 group dial.
Proof.
  split;[intro k;unfold group;destruct (isPow k),(guide k);lia|].
  split.
  - intros c b. unfold dial. destruct (c=?2);[lia|apply Nat.mod_upper_bound;lia].
  - destruct schedule as [g G].
    exists (fun n t j=>if (isPow n && (t=?0))%bool then n else g 0 n t j).
    intros k [K|[i ->]] b j.
    + rewrite pattern by easy. destruct (isPow (seen k b)) eqn:E.
      * rewrite (proj2 (Nat.eqb_neq _ _) (reserved _ _ K E)). exact (G k K b j).
      * exact (G k K b j).
    + rewrite !uniform. unfold group,dial. rewrite powers;easy.
Qed.
Lemma repeat8 c b : dial c (b+8)=dial c b.
Proof.
  unfold dial,three. rewrite Nat.Div0.add_mod,Nat.Div0.mod_same,Nat.add_0_r,Nat.Div0.mod_mod. easy.
Qed.

Lemma restriction h f : solves h f -> answers hidden (fun k=>f (h k)).
Proof. intros [g G]. exists (fun _=>g). intros k K b j;exact (G k (or_introl K) b j). Qed.
Lemma split_at h f m k :
  solves h f -> seven k -> seen k 0=2^m -> seen k 1<>2^m ->
  forall b,f (h k) 0<>f (h (2^m)) b.
Proof.
  intros [g G] K E N b F. apply N.
  pose proof (G (2^m) (or_intror (ex_intro _ m eq_refl)) b 1) as T.
  rewrite !uniform in T. refine (eq_trans (eq_sym (G k (or_introl K) 0 1)) _).
  rewrite E,F;easy.
Qed.

Lemma eight h f : solves h f ->
  forall b,f (h 11) 0<>f (h 8) b /\ f (h 14) 0<>f (h 8) b.
Proof.
  intros H b. split.
  - apply (split_at h f 3 11 H).
    + left;easy.
    + apply Nat2Z.inj. rewrite all11;easy.
    + intro E;apply (f_equal Z.of_nat) in E. rewrite all11 in E. discriminate.
  - apply (split_at h f 3 14 H).
    + right;left;easy.
    + apply Nat2Z.inj. rewrite SixTables.all14;easy.
    + intro E;apply (f_equal Z.of_nat) in E. rewrite SixTables.all14 in E. discriminate.
Qed.
Lemma sixty_four h f : solves h f ->
  forall b,f (h 91) 0<>f (h 64) b /\ f (h 123) 0<>f (h 64) b.
Proof.
  intros H b. split.
  - apply (split_at h f 6 91 H).
    + do 5 right;left;easy.
    + apply Nat2Z.inj. rewrite SixTables.all91;easy.
    + intro E;apply (f_equal Z.of_nat) in E. rewrite SixTables.all91 in E. discriminate.
  - apply (split_at h f 6 123 H).
    + do 6 right;left;easy.
    + apply Nat2Z.inj. rewrite SixTables.all123;easy.
    + intro E;apply (f_equal Z.of_nat) in E. rewrite SixTables.all123 in E. discriminate.
Qed.

Lemma lower a m h f : design a m h f -> 3<=a /\ 3<=m.
Proof.
  intros [U [V W]].
  pose proof (need _ _ 11 0 14 0 (restriction _ _ W) ltac:(unfold wires;cbn [In];intuition) eq_refl) as N.
  destruct (eight _ _ W 0) as [A B]. split.
  - apply (triangle3 _ _ _ _ (U 11) (U 14) (U 8));congruence.
  - exact (triangle3 _ _ _ _ (V _ _) (V _ _) (V _ _) N B A).
Qed.
Theorem bill a m : price a m <-> 3<=a /\ 3<=m.
Proof.
  split;[intros [h [f T]];apply (lower _ _ _ _ T)|].
  intros [U V]. destruct reach as [A [B C]]. exists group,dial.
  split;[intro k;specialize (A k);lia|]. split;[intros c b;specialize (B c b);lia|easy].
Qed.

Lemma quiet h f :
   design 3 3 h f -> forall i, i=8 \/ i=64 -> forall b c,f (h i) b=f (h i) c.
Proof.
  intros [_ [V W]] i [-> | ->] b c.
  - pose proof (need _ _ 11 0 14 0 (restriction _ _ W) ltac:(unfold wires;cbn [In];intuition) eq_refl) as N.
    destruct (eight _ _ W b) as [A B], (eight _ _ W c) as [C D].
    exact (forced_return _ _ _ _ (V _ _) (V _ _) (V _ _) (V _ _) A N C (not_eq_sym B) D).
  - pose proof (need _ _ 91 0 123 0 (restriction _ _ W) ltac:(unfold wires;cbn [In];intuition) eq_refl) as N.
    destruct (sixty_four _ _ W b) as [A B], (sixty_four _ _ W c) as [C D].
    exact (forced_return _ _ _ _ (V _ _) (V _ _) (V _ _) (V _ _) A N C (not_eq_sym B) D).
Qed.

Lemma unused h f k : design 3 3 h f -> seven k -> h k<>h 8.
Proof.
  intros D K E. pose proof (quiet h f D) as Q. destruct D as [L [_ A]].
  pose proof (restriction _ _ A) as T.
  assert (V : forall t i j, In ((t,i),(t,j)) wires -> forall r,r=8 \/ r=64 -> h t<>h r).
  { intros t i j M r R H. apply (need _ _ t i t j T M eq_refl).
    rewrite H. apply Q;easy. }
  unfold seven,keys in K;cbn [In] in K.
  destruct K as [<-|[<-|[<-|[<-|[<-|[<-|[<-|F]]]]]]];try contradiction.
  - exact (V 11 9 10 ltac:(unfold wires;cbn [In];intuition) 8 (or_introl eq_refl) E).
  - exact (V 14 6 7 ltac:(unfold wires;cbn [In];intuition) 8 (or_introl eq_refl) E).
  - exact (V 27 12 13 ltac:(unfold wires;cbn [In];intuition) 8 (or_introl eq_refl) E).
  - exact (V 29 8 9 ltac:(unfold wires;cbn [In];intuition) 8 (or_introl eq_refl) E).
  - exact (V 46 9 11 ltac:(unfold wires;cbn [In];intuition) 8 (or_introl eq_refl) E).
  - exact (V 91 14 15 ltac:(unfold wires;cbn [In];intuition) 8 (or_introl eq_refl) E).
  - pose proof (need _ _ 11 0 14 0 T ltac:(unfold wires;cbn [In];intuition) eq_refl) as N.
    assert (H : h 11<>h 14) by congruence.
    assert (R : h 8=h 64).
    { apply (forced_return (h 11) (h 8) (h 14) (h 64));try apply L.
      - apply (V 11 9 10);[unfold wires;cbn [In];intuition|auto].
      - exact H.
      - apply (V 11 9 10);[unfold wires;cbn [In];intuition|auto].
      - apply not_eq_sym,(V 14 6 7);[unfold wires;cbn [In];intuition|auto].
      - apply (V 14 6 7);[unfold wires;cbn [In];intuition|auto]. }
    destruct (sixty_four _ _ A 0) as [_ M]. congruence.
Qed.
Theorem minimum p : cycle 3 3 p -> 0<p -> 8<=p.
Proof.
  intros [h [f [D R]]] P.
  pose proof (fun k=>unused h f k D) as I. destruct D as [U [V W]].
  pose proof (restriction _ _ W) as T.
  pose proof (need _ _ 11 0 14 0 T ltac:(unfold wires;cbn [In];intuition) eq_refl) as N.
  assert (A : h 11<>h 14) by congruence.
  set (q:=fun k=>h k=?h 14).
  set (g:=fun c:bool=>f (if c then h 14 else h 11)).
  apply (least q p);[|exact P]. exists g. split;[intros c b;apply V|].
  split;[|intros c b;apply R]. destruct T as [r T]. exists r.
  intros k K b j. unfold use,g,q. destruct (Nat.eqb_spec (h k) (h 14)) as [E|E].
  - rewrite <-E. exact (T k K b j).
  - assert (Y:h k=h 11).
    { apply (forced_return (h 8) (h k) (h 14) (h 11));try apply U;try easy;
      apply not_eq_sym,I;unfold seven,keys;cbn [In];auto. }
    rewrite <-Y. exact (T k K b j).
Qed.
