From Stdlib Require Import List Arith Bool Lia PeanoNat.
Require LastCrate.
Import ListNotations.
Module L := LastCrate.

Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition detector (m:nat) := L.BookSize 2 m.
Definition chooseTag (m:nat) (p:(L.Book -> nat) -> Prop) :=
 exists tag, (forall x, tag x < m) /\ p tag.
Definition ok (_:nat) (tag:L.Book -> nat) := exists read:L.Book -> nat -> bool,
 forall x z, L.feasible 2 x z -> (read z (tag x) = true <-> x = z).
Definition anyBook (p:L.Book -> Prop) := forall z, NoDup z -> p z.
Definition anyMark (m:nat) (p:nat -> Prop) := exists v, v < m /\ p v.
Definition coversBoth (_:nat) (tag:L.Book -> nat) (z:L.Book) (v:nat) :=
 forall k, 0 < k -> k <= 2 ->
 exists x, L.feasible 2 x z /\ length x - length z = k /\ tag x = v.

Definition Flexible : nat -> Prop :=
fun m => chooseTag m (fun t => both (ok m t)
  (anyBook (fun z => anyMark m (fun v => coversBoth m t z v))))
.

Definition Fixed : nat -> Prop :=
fun m => chooseTag m (fun t => both (ok m t)
  (anyMark m (fun v => anyBook (fun z => coversBoth m t z v))))
.

Definition MinimumLaw : Prop :=
allN (fun m => iffP (detector m) (leN 3 m))
.

Definition FiveLaw : Prop :=
allN (fun m => iffP (Flexible m) (leN 5 m))
.

Definition NoCommonLaw : Prop :=
allN (fun m => negP (Fixed m))
.

Theorem minimum_law : MinimumLaw.
Proof. exact (L.book_law 2). Qed.

Lemma downward x y : L.kept x y -> incl y x /\ (NoDup x -> NoDup y).
Proof.
  intro sub. induction sub as [|i x y sub [inc nd]|i x y sub [inc nd]].
  - split; auto using incl_refl.
  - split.
    + intros u mem. right. auto.
    + intros n. inversion n; auto.
  - split.
    + intros u [e|mem]; [left; assumption|right; auto].
    + intros n. inversion n as [|? ? no uniq]; subst. constructor; auto.
Qed.

Lemma chain x y z : L.kept x y -> L.kept y z -> L.kept x z.
Proof.
  intros h. revert z. induction h; intros z g.
  - exact g.
  - apply L.lose; auto.
  - inversion g; subst; [apply L.lose|apply L.retain]; auto.
Qed.

Lemma between x z : L.kept x z -> length z < length x ->
  exists y, L.kept x y /\ L.kept y z /\ length y = S (length z).
Proof.
  intro h. induction h as [|i x y sub ih|i x y sub ih]; cbn; intros lt.
  - lia.
  - exists (i::y). split; [now apply L.retain|]. split; [apply L.lose, L.keep_all|reflexivity].
  - destruct (ih ltac:(lia)) as [b [xb [by_ eq]]].
    exists (i::b). split; [now apply L.retain|]. split; [now apply L.retain|cbn; lia].
Qed.

Definition longer (z x:L.Book) := NoDup x /\ L.kept x z /\ length x = S (length z).

Lemma separate m t : ok m t -> forall x z, NoDup x -> L.kept x z ->
  length z < length x -> length x <= length z + 2 -> t x <> t z.
Proof.
  intros [read det] x z nd sub lt bound eq.
  pose proof (proj2 (downward _ _ sub) nd) as nz.
  assert (sameZ : L.feasible 2 z z) by (split; [assumption|split; [apply L.keep_all|lia]]).
  assert (a : read z (t x) = true) by (rewrite eq; now apply (proj2 (det z z sameZ))).
  apply (proj1 (det x z (conj nd (conj sub bound)))) in a. subst. lia.
Qed.

Lemma fork m t z v : ok m t -> coversBoth m t z v ->
  exists a b, longer z a /\ longer z b /\ t a <> t b.
Proof.
  intros safe many.
  destruct (many 1 ltac:(lia) ltac:(lia)) as [a [[na [az _]] [la ea]]].
  destruct (many 2 ltac:(lia) ltac:(lia)) as [u [[nu [uz _]] [lu eu]]].
  destruct (between _ _ uz ltac:(lia)) as [b [ub [bz lb]]].
  exists a,b. split; [unfold longer; repeat split; try assumption; lia|].
  split.
  - split; [exact (proj2 (downward _ _ ub) nu)|auto].
  - rewrite ea, <-eu. apply (separate _ _ safe _ _ nu ub); lia.
Qed.

Lemma lower m : Flexible m -> 5 <= m.
Proof.
  intros [t [bound [safe many]]].
  destruct (many [] (NoDup_nil nat)) as [v [_ start]].
  destruct (fork _ _ _ _ safe start) as [a [b [[_ [_ la]] [[_ [_ lb]] diff]]]].
  destruct a as [|i [|i' x]], b as [|j [|j' y]]; cbn in la,lb; try lia.
  assert (ij : i <> j) by (intros ->; contradiction).
  assert (nd : NoDup [i;j]) by (repeat constructor; cbn; intuition).
  destruct (many _ nd) as [l [_ next]].
  destruct (fork _ _ _ _ safe next) as [p [q [[np [pij lp]] [[nq [qij lq]] pq]]]].
  assert (si : L.kept [i;j] [i]) by (apply L.retain,L.lose,L.empty).
  assert (sj : L.kept [i;j] [j]) by (apply L.lose,L.keep_all).
  cbn in lp,lq.
  pose proof (separate _ _ safe _ _ nd si ltac:(cbn;lia) ltac:(cbn;lia)).
  pose proof (separate _ _ safe _ _ nd sj ltac:(cbn;lia) ltac:(cbn;lia)).
  assert (above : forall w, NoDup w -> L.kept w [i;j] -> length w = 3 ->
     t w <> t [i;j] /\ t w <> t [i] /\ t w <> t [j]).
  { intros w nw sw lw. repeat split; apply (separate _ _ safe); try assumption; try (cbn;lia).
    - exact (chain _ _ _ sw si).
    - exact (chain _ _ _ sw sj). }
  destruct (above p np pij lp) as [a [b c]].
  destruct (above q nq qij lq) as [d [e f]].
  set (ls := [t p;t q;t [i;j];t [i];t [j]]).
  assert (five : NoDup ls) by (unfold ls; repeat constructor; cbn; intuition congruence).
  assert (inside : incl ls (seq 0 m)).
  { intros x mem. apply in_seq. split; [lia|]. cbn in mem.
    destruct mem as [<-|[<-|[<-|[<-|[<-|[]]]]]]; apply bound. }
  pose proof (NoDup_incl_length five inside) as count.
  rewrite length_seq in count. exact count.
Qed.

Definition weight i := if i mod 2 =? 0 then 2 else 1.
Fixpoint total (x:L.Book) : nat :=
 match x with [] => 0 | i::xs => weight i + total xs end.
Definition stamp (x:L.Book) := total x mod 5.

Lemma price_bounds x z : L.kept x z ->
  total z + length x <= total x + length z /\
  total x + 2*length z <= total z + 2*length x.
Proof.
  intro k. induction k; cbn [length total]; try lia.
  unfold weight. destruct (i mod 2 =? 0); lia.
Qed.

Lemma detects m : ok m stamp.
Proof.
  exists (fun z v => v =? stamp z). intros x z [_ [sub gap]].
  rewrite Nat.eqb_eq. split; [|intros ->; reflexivity].
  intro eq. destruct (L.kept_bounds _ _ sub) as [le uniq].
  destruct (price_bounds _ _ sub). unfold stamp in eq.
  pose proof (L.exact_short 5 (total z) (total x) ltac:(lia) ltac:(lia)) as v.
  rewrite eq, L.exact_short in v by lia. apply uniq. lia.
Qed.

Definition limit (z:L.Book) := fold_right Nat.add 0 z.
Lemma fresh i z : limit z < i -> ~In i z.
Proof.
  induction z; intro e; [easy|].
  change (a + limit z < i) in e. intros [eq|tail]; [lia|]. apply IHz; [lia|assumption].
Qed.

Theorem five_law : FiveLaw.
Proof.
  intro m. split; [apply lower|]. intro h. unfold leN in h.
  exists stamp. split.
  { intro x. unfold stamp. pose proof (Nat.mod_upper_bound (total x) 5 ltac:(lia)). lia. }
  split; [apply detects|]. intros z nz.
  exists ((2+total z) mod 5). split.
  { pose proof (Nat.mod_upper_bound (2+total z) 5 ltac:(lia)). lia. }
  pose (u := S (limit z)). pose (i := 2*u). pose (j := 1+2*u). pose (k := 3+2*u).
  assert (ni : ~In i z) by (apply fresh; unfold i,u; lia).
  assert (nj : ~In j z) by (apply fresh; unfold j,u; lia).
  assert (nk : ~In k z) by (apply fresh; unfold k,u; lia).
  assert (mi : 0 = i mod 2) by (apply (Nat.mod_unique i 2 u); unfold i; lia).
  assert (mj : 1 = j mod 2) by (apply (Nat.mod_unique j 2 u); unfold j; lia).
  assert (mk : 1 = k mod 2) by (apply (Nat.mod_unique k 2 (S u)); unfold k; lia).
  assert (wi : weight i = 2) by (unfold weight; now rewrite <-mi).
  assert (wj : weight j = 1) by (unfold weight; now rewrite <-mj).
  assert (wk : weight k = 1) by (unfold weight; now rewrite <-mk).
  intros d pos hi. assert (cases : d=1 \/ d=2) by lia. destruct cases as [->| ->].
  - exists (i::z). unfold L.feasible,stamp. cbn [length total]. rewrite wi.
    repeat split; auto using L.lose,L.keep_all; try lia. now constructor.
  - exists (j::k::z). unfold L.feasible,stamp. cbn [length total]. rewrite wj,wk.
    repeat split; auto using L.lose,L.keep_all; try lia.
    constructor; [cbn; intros [eq|e]; [unfold j,k in eq; lia|contradiction]|now constructor].
Qed.

Theorem no_common_law : NoCommonLaw.
Proof.
  intros m [t [_ [safe [v [_ all]]]]].
  destruct (all [] (NoDup_nil nat) 1 ltac:(lia) ltac:(lia)) as [x [[nx _] [_ ex]]].
  destruct (all x nx 1 ltac:(lia) ltac:(lia)) as [y [[ny [sub le]] [ly ey]]].
  apply (separate m t safe y x ny sub ltac:(lia) le). congruence.
Qed.
