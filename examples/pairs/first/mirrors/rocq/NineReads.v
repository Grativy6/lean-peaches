From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.
Open Scope nat_scope.

(* Ember. Original data copyright 2026 Onur Eşer, CC BY 4.0.
   Hearthline Wick permuted the sites and changed 64 colors.
   Room A adds a leading zero for one-based reading. See CREDIT.md. *)
Definition table : list nat := [
  0;1;3;0;5;0;2;1;2;2;2;0;4;4;3;5;1;3;5;1;3;5;2;3;1;0;0;2;4;5;1;4;4;3;0;
  4;1;5;5;3;5;2;0;5;3;3;5;1;3;0;1;5;3;2;5;0;0;5;4;1;3;1;5;0;0;5;2;1;5;2;
  2;5;0;5;4;4;3;4;0;3;4;4;1;4;1;0;0;5;1;2;1;4;1;5;0;3;1;4;3;4;4;5;1;3;5;
  2;3;5;0;0;3;3;2;1;3;5;0;4;5;3;4;5;3;0;0;1;5;1;2;5;1;0;3;2;5;3;4;5;3;0;
  4;3;4;4;4;0;0;2;5;2;1;5;2;0;5;0;1;3;1;4;3;0;5;2;2;5;2;1;0;3;5;1;3;5;0;
  0;0;2;3;1;2;3;5;0;5;4;4;5;3;4;5;3;0;1;3;2;2;3;5;1;3;5;1;3;5;0;0;0;2;5;
  3;2;2;0;0;3;1;5;5;3;0;0;0;5;1;2;5;2;0;4;4;3;4;1;3;0;1;5;4;1;5;1;0;0;2;
  5;4;1;4;4;3;0;4;3;4;4;3;0;0;5;2;3;5;2;1;0;0;2;1;3;1;4;0;0;0;4;1;3;1;2;
  0;0;1;2;5;3;2;5;0;0;3;4;4;3;4;0;3;4;4;1;4;5;2;0;0;1;5;1;4;5;1;0;3;1;4;
  3;4;4;0;2;5;2;1;5;0;0;0;3;5;5;1;3;0;0;2;2;3;5;2;3;0;0;5;3;1;5;3;1;5;3;
  2;2;3;1;0;3;5;4;3;5;4;4;5;0;0;3;2;1;3;2;0;0;0;5;3;1;5;3;0;1;2;5;2;2;5;
  0;3;4;1;3;1;0;5;0;2;5;1;2;5;2;0;0;4;4;4;3;4;0;3;5;4;3;5;2;3;0;1;5;2;1;
  5;1;0;0;3;5;4;3;5;4;0;5;3;1;2;3;3;0;0;5;3;2;5;3;1;5;4;4;3;4;1;3;0;5;1;
  4;1;2;1;5;0;0;1;4;1;4;4;3;0;4;3;4;4;5;0;5;2;2;5;1;2;5;0;0;5;1;3;1;4;5;
  0;0;5;2;3;5;1;0;3;1;5;3;3;5;0;2;5;3;5;5;1;4;0;3;4;4;1;5;4;2;0;0;1;3;2;
  5;3;1;5;3;1;5;3;4;4;0;2;2;2;1;2;0;5;0;3;1].
Definition code (i : nat) := nth i table 0.
Definition Deck := list nat.
Definition Paint := nat -> nat.
Definition allPaint (p : Paint -> Prop) := forall c, p c.
Definition existsPaint (p : Paint -> Prop) := exists c, p c.
Definition allDeck (p : Deck -> Prop) := forall s, p s.
Definition allN (p : nat -> Prop) := forall n, p n.
Definition given (p q : Prop) := p -> q.
Definition both (p q : Prop) := p /\ q.
Definition either (p q : Prop) := p \/ q.
Definition deny (p : Prop) := ~p.
Definition iffP (p q : Prop) := p <-> q.
Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition different (a b : nat) := a <> b.
Definition color (i : nat) := i < 6.
Definition valid (i : nat) := 0 < i /\ i <= 545.
Definition agrees (s : Deck) (c : Paint) := forall i, In i s -> c i = code i.
Definition observe (s : Deck) (i : nat) := In i s /\ 0 < i /\ i <= 273 /\ i <> 182.
Definition banned (s : Deck) (k : nat) :=
  exists i j, observe s i /\ observe s j /\ code i = k /\ code j = k /\
    (i + 182 = j \/ i + j = 182 \/ i + j = 364).
Definition cost (s : Deck) := length s.
Definition nine := [24;25;44;70;91;112;138;158;207].
Definition legal (c : Paint) :=
  forall x y, 0<x -> 0<y -> x+y<546 -> c x = c y -> c x <> c (x+y).
Definition palette (c : Paint) := forall i, 0<i -> i<=545 -> c i < 6.
Definition low (c : Paint) := forall i, 0<i -> i<=273 -> c i = code i.
Definition mismatch (c : Paint) (i : nat) := 0<i /\ i<=272 /\ c i <> c (546-i).
Definition oneBreak (c : Paint) := forall i j, mismatch c i -> mismatch c j -> i = j.
Definition twoBreaks (c : Paint) := forall i j k,
  mismatch c i -> mismatch c j -> mismatch c k -> i=j \/ i=k \/ j=k.

Definition direct : Deck -> Prop :=
  fun s => allN (fun a => allN (fun b =>
    given (both (color a) (both (color b) (different a b)))
      (either (banned s a) (banned s b))))
.

Definition fixedPrefix : Paint -> Prop :=
  fun c => both (legal c) (both (palette c) (low c))
.

Definition EntryLaw : Prop :=
  both (fixedPrefix code) (both (twoBreaks code)
    (allN (fun i => iffP (mismatch code i) (either (eqN i 182) (eqN i 207)))))
.

Definition UniqueLaw : Prop :=
  allPaint (fun c => given (fixedPrefix c) (given (twoBreaks c)
    (allN (fun i => given (valid i) (eqN (c i) (code i))))))
.

Definition MinimumLaw : Prop :=
  both (existsPaint (fun c => both (fixedPrefix c) (twoBreaks c)))
    (deny (existsPaint (fun c => both (fixedPrefix c) (oneBreak c))))
.

Definition ForceLaw : Prop :=
  allDeck (fun s => given (direct s) (allPaint (fun c =>
    given (both (legal c) (both (palette c) (agrees s c))) (deny (oneBreak c)))))
.

Definition PriceLaw : Prop :=
  allDeck (fun s => given (direct s) (leN 9 (cost s)))
.

Definition NineLaw : Prop :=
  both (direct nine) (eqN (cost nine) 9)
.

Definition SparseLaw : Prop :=
  allPaint (fun c => given (both (legal c) (both (palette c) (agrees nine c)))
    (deny (oneBreak c)))
.

Definition rowOK (x : nat) : bool :=
  forallb (fun y => negb ((code x =? code y) && (code x =? code (x+y))))
    (seq 1 (545-x)).
Definition breaksOK (i : nat) : bool :=
  Bool.eqb (negb (code i =? code (546-i))) ((i =? 182) || (i =? 207)).

Lemma table_ok : forallb (fun i => (code i <? 6) && rowOK i) (seq 1 545) = true /\
    forallb breaksOK (seq 1 272) = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

Lemma entries (x : nat) (hx : 0 < x) (hu : x <= 545) :
  code x < 6 /\ rowOK x = true.
Proof.
  pose proof (proj1 table_ok) as H.
  rewrite forallb_forall in H.
  specialize (H x ltac:(apply in_seq; lia)).
  now rewrite andb_true_iff, Nat.ltb_lt in H.
Qed.

Lemma valid_entry : legal code.
Proof.
  intros x y hx hy hsum equal same.
  pose proof (proj2 (entries x hx ltac:(lia))) as H.
  unfold rowOK in H. rewrite forallb_forall in H.
  specialize (H y ltac:(apply in_seq; lia)).
  rewrite <- equal, <- same, !Nat.eqb_refl in H. discriminate.
Qed.

Lemma exact_breaks (i : nat) : mismatch code i <-> i = 182 \/ i = 207.
Proof.
  destruct (le_dec 1 i); [|unfold mismatch; lia].
  destruct (le_dec i 272); [|unfold mismatch; lia].
  pose proof (proj2 table_ok) as H.
  rewrite forallb_forall in H.
  specialize (H i ltac:(apply in_seq; lia)).
  unfold breaksOK in H.
  rewrite Bool.eqb_true_iff in H.
  unfold mismatch.
  rewrite <- (Nat.eqb_eq i 182), <- (Nat.eqb_eq i 207), <- orb_true_iff, <- H.
  rewrite negb_true_iff, Nat.eqb_neq. tauto || lia.
Qed.

Theorem entry_law : EntryLaw.
Proof.
  split.
  - split; [exact valid_entry|]. split.
    + intros i hi hu. exact (proj1 (entries i hi hu)).
    + intros i hi hu. reflexivity.
  - split.
    + intros i j k. rewrite !exact_breaks. lia.
    + exact exact_breaks.
Qed.

Lemma forced (c : Paint) (h : legal c) : mismatch c 182.
Proof.
  split; [lia|]. split; [lia|]. exact (h 182 182 ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
Qed.

Lemma rules_out (s : Deck) (c : Paint) (k : nat) (h : legal c)
    (o : oneBreak c) (seen : agrees s c) (b : banned s k) :
    c 182 <> k /\ c 364 <> k.
Proof.
  destruct b as [i [j [[mi [hi [ui ni]]] [[mj [hj [uj nj]]] [ci [cj d]]]]]].
  assert (pi : c i = k) by (rewrite (seen i mi); assumption).
  assert (pj : c j = k) by (rewrite (seen j mj); assumption).
  assert (mr : c (546-j) = k).
  { destruct (Nat.eq_dec j 273) as [E|E].
    - replace (546-j) with j by lia. exact pj.
    - destruct (Nat.eq_dec (c j) (c (546-j))) as [H|H].
      + now rewrite <- H.
      + exfalso. apply nj. apply o; [unfold mismatch; lia|exact (forced c h)]. }
  assert (gap : forall t u, 0<t -> u<546 -> i+t=u -> c u=k -> c t<>k).
  { intros t u ht hu E F K. apply (h i t hi ht ltac:(lia) ltac:(congruence)). congruence. }
  assert (add : forall t u, t<546 -> 0<u -> i+u=t -> c u=k -> c t<>k).
  { intros t u ht hu E F K. apply (h i u hi hu ltac:(lia) ltac:(congruence)). congruence. }
  destruct d as [d|[d|d]]; split.
  - apply (gap 182 j); lia.
  - apply (add 364 (546-j)); lia.
  - apply (add 182 j); lia.
  - apply (gap 364 (546-j)); lia.
  - apply (gap 182 (546-j)); lia.
  - apply (add 364 j); lia.
Qed.

Theorem force_law : ForceLaw.
Proof.
  intros s D c [h [six seen]] one.
  pose proof (proj2 (proj2 (forced c h))) as E.
  destruct (D (c 182) (c 364) (conj (six 182 ltac:(lia) ltac:(lia))
    (conj (six 364 ltac:(lia) ltac:(lia)) E))) as [B|B].
  - apply (proj1 (rules_out s c _ h one seen B)). reflexivity.
  - apply (proj2 (rules_out s c _ h one seen B)). reflexivity.
Qed.

Definition votes (s : Deck) (k : nat) := length (filter (fun i => code i =? k) s).

Lemma spent (s : Deck) :
  votes s 0 + votes s 1 + votes s 2 + votes s 3 + votes s 4 + votes s 5 <= length s.
Proof.
  induction s as [|t s ih]; [reflexivity|].
  unfold votes in *. cbn [filter length].
  destruct (code t) as [|[|[|[|[|[|u]]]]]]; cbn [Nat.eqb length]; lia.
Qed.

Lemma charge (s : Deck) (k : nat) (B : banned s k) :
    (if k =? 4 then 1 else 2) <= votes s k.
Proof.
  destruct B as [i [j [[mi [hi [ui ni]]] [[mj [hj [uj nj]]] [ci [cj d]]]]]].
  assert (both_seen : forall t, In t s -> code t = k ->
    In t (filter (fun u => code u =? k) s)).
  { intros t mem E. rewrite filter_In. split; [exact mem|now apply Nat.eqb_eq]. }
  pose proof (both_seen i mi ci) as p. pose proof (both_seen j mj cj) as q.
  unfold votes. destruct (filter _ s) as [|x [|y xs]].
  - inversion p.
  - cbn in p,q. assert (E : i=j) by intuition congruence.
    assert (K : i=91) by lia. rewrite K in ci.
    change (4=k) in ci. subst k. reflexivity.
  - cbn [length]. destruct (k =? 4); lia.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros s D. unfold leN, cost.
  pose proof (spent s) as total.
  assert (rest : forall i, i < 6 -> votes s i < (if i =? 4 then 1 else 2) ->
    forall j, j < 6 -> j = i \/ (if j =? 4 then 1 else 2) <= votes s j).
  { intros i hi lowvotes j hj. destruct (Nat.eq_dec j i) as [E|E]; [left; exact E|right].
    destruct (D j i (conj hj (conj hi E))) as [J|I].
    - exact (charge _ _ J).
    - pose proof (charge _ _ I). lia. }
  assert (paid : forall i, i < 6 ->
      (if i =? 4 then 1 else 2) <= votes s i \/ 9 <= length s).
  { intros i hi.
    destruct (le_lt_dec (if i =? 4 then 1 else 2) (votes s i)) as [L|L]; [left; exact L|].
    right. specialize (rest i hi L).
    pose proof (rest 0 ltac:(lia)) as p0.
    pose proof (rest 1 ltac:(lia)) as p1.
    pose proof (rest 2 ltac:(lia)) as p2.
    pose proof (rest 3 ltac:(lia)) as p3.
    pose proof (rest 4 ltac:(lia)) as p4.
    pose proof (rest 5 ltac:(lia)) as p5.
    cbn [Nat.eqb] in p0,p1,p2,p3,p4,p5. lia. }
  destruct (paid 0 ltac:(lia)) as [h0|ok]; [|exact ok].
  destruct (paid 1 ltac:(lia)) as [h1|ok]; [|exact ok].
  destruct (paid 2 ltac:(lia)) as [h2|ok]; [|exact ok].
  destruct (paid 3 ltac:(lia)) as [h3|ok]; [|exact ok].
  destruct (paid 4 ltac:(lia)) as [h4|ok]; [|exact ok].
  destruct (paid 5 ltac:(lia)) as [h5|ok]; [|exact ok].
  cbn [Nat.eqb] in h0,h1,h2,h3,h4,h5. lia.
Qed.

Theorem nine_law : NineLaw.
Proof.
  assert (each : forall k, k < 5 -> banned nine k).
  { intros k h.
    assert (E : k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4) by lia.
    destruct E as [E|[E|[E|[E|E]]]]; subst k.
    - exists 25,207. unfold observe. repeat split; try reflexivity; simpl; tauto || lia.
    - exists 24,158. unfold observe. repeat split; try reflexivity; simpl; tauto || lia.
    - exists 70,112. unfold observe. repeat split; try reflexivity; simpl; tauto || lia.
    - exists 44,138. unfold observe. repeat split; try reflexivity; simpl; tauto || lia.
    - exists 91,91. unfold observe. repeat split; try reflexivity; simpl; tauto || lia.
  }
  split; [|reflexivity].
  intros a b [ha [hb d]]. unfold color in *. unfold different in d.
  destruct (lt_dec a 5); [left|right]; apply each; lia.
Qed.

Theorem sparse_law : SparseLaw.
Proof.
  exact (force_law nine (proj1 nine_law)).
Qed.

Theorem minimum_law : MinimumLaw.
Proof.
  split.
  - exists code. exact (conj (proj1 entry_law) (proj1 (proj2 entry_law))).
  - intros [c [[g [p pref]] few]].
    assert (visible : agrees nine c).
    { intros i H. apply pref; unfold nine in H; cbn in H; lia. }
    exact (sparse_law c (conj g (conj p visible)) few).
Qed.

Lemma excluded (c : Paint) (g : legal c) (pref : low c) (x y t k : nat)
    (hx : 1 <= x <= 273) (hy : 1 <= y <= 273) (ht : x+y=t) (hu : t<=545)
    (X : code x = k) (Y : code y = k) : c t <> k.
Proof.
  assert (A : c x = k) by (rewrite pref; [assumption|lia|lia]).
  assert (B : c y = k) by (rewrite pref; [assumption|lia|lia]).
  intro H. apply (g x y ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence)). congruence.
Qed.

Lemma color364 (c : Paint) (g : legal c) (p : palette c) (pref : low c) (few : twoBreaks c) :
  c 364 = 0.
Proof.
  pose proof (excluded c g pref 96 268 364 1 ltac:(lia) ltac:(lia) eq_refl ltac:(lia) eq_refl eq_refl) as h1.
  pose proof (excluded c g pref 152 212 364 2 ltac:(lia) ltac:(lia) eq_refl ltac:(lia) eq_refl eq_refl) as h2.
  pose proof (excluded c g pref 95 269 364 3 ltac:(lia) ltac:(lia) eq_refl ltac:(lia) eq_refl eq_refl) as h3.
  pose proof (excluded c g pref 182 182 364 5 ltac:(lia) ltac:(lia) eq_refl ltac:(lia) eq_refl eq_refl) as h5.
  assert (h4 : c 364 <> 4).
  { intro e.
    assert (a : c 83 = 4) by (rewrite pref; [reflexivity|lia|lia]).
    assert (b : c 99 = 4) by (rewrite pref; [reflexivity|lia|lia]).
    assert (f : mismatch c 83).
    { split; [lia|]. split; [lia|]. change (c 83 <> c 463).
      pose proof (g 99 364 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H.
      change (c 99 <> c 463) in H. lia. }
    assert (j : mismatch c 99).
    { split; [lia|]. split; [lia|]. change (c 99 <> c 447).
      pose proof (g 83 364 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H.
      change (c 83 <> c 447) in H. lia. }
    pose proof (few 182 83 99 (forced c g) f j). lia. }
  pose proof (p 364 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma position207 (c : Paint) (g : legal c) (pref : low c) (z : c 364 = 0) :
  mismatch c 207.
Proof.
  assert (a : c 25 = 0) by (rewrite pref; [reflexivity|lia|lia]).
  assert (b : c 207 = 0) by (rewrite pref; [reflexivity|lia|lia]).
  split; [lia|]. split; [lia|]. change (c 207 <> c 339). intro E.
  pose proof (g 25 339 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H.
  change (c 25 <> c 364) in H. lia.
Qed.

Lemma color339 (c : Paint) (g : legal c) (p : palette c) (pref : low c) (f : mismatch c 207) :
  c 339 = 3.
Proof.
  assert (a : c 207 = 0) by (rewrite pref; [reflexivity|lia|lia]).
  pose proof (proj2 (proj2 f)) as h0. change (c 207 <> c 339) in h0.
  pose proof (excluded c g pref 92 247 339 1 ltac:(lia) ltac:(lia) eq_refl ltac:(lia) eq_refl eq_refl) as h1.
  pose proof (excluded c g pref 112 227 339 2 ltac:(lia) ltac:(lia) eq_refl ltac:(lia) eq_refl eq_refl) as h2.
  pose proof (excluded c g pref 91 248 339 4 ltac:(lia) ltac:(lia) eq_refl ltac:(lia) eq_refl eq_refl) as h4.
  pose proof (excluded c g pref 121 218 339 5 ltac:(lia) ltac:(lia) eq_refl ltac:(lia) eq_refl eq_refl) as h5.
  pose proof (p 339 ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros c [g [p pref]] few i [hi hu]. unfold eqN.
  destruct (le_dec i 273); [apply pref; lia|].
  pose proof (color364 c g p pref few) as z.
  pose proof (position207 c g pref z) as f.
  destruct (Nat.eq_dec i 364) as [E|E]; [now subst i|].
  destruct (Nat.eq_dec i 339) as [F|F]; [subst i; exact (color339 c g p pref f)|].
  set (j:=546-i).
  assert (H : 0 < j /\ j <= 272 /\ j <> 182 /\ j <> 207) by (unfold j; lia).
  assert (P : c j = c (546-j)).
  { destruct (Nat.eq_dec (c j) (c (546-j))) as [yes|no]; [exact yes|].
    exfalso. pose proof (few 182 207 j (forced c g) f (conj (proj1 H) (conj (proj1 (proj2 H)) no))). lia. }
  assert (Q : code j = code (546-j)).
  { destruct (Nat.eq_dec (code j) (code (546-j))) as [yes|no]; [exact yes|].
    exfalso. pose proof (proj1 (exact_breaks j) (conj (proj1 H) (conj (proj1 (proj2 H)) no))). lia. }
  replace (546-j) with i in P,Q by (unfold j; lia).
  rewrite <- P, <- Q. apply pref; lia.
Qed.
