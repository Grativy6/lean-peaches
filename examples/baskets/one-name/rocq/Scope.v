From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames.
Import ListNotations.

Inductive Shop := names | quotes | printer | quota | lamp | marks | last.
Definition Book := Shop -> list nat.
Definition Mark := Shop -> nat.
Definition allShop (p : Shop -> Prop) := forall x, p x.
Definition allBook (p : Book -> Prop) := forall t, p t.
Definition allMark (p : Mark -> Prop) := forall f, p f.
Definition someMark (p : Mark -> Prop) := exists f, p f.
Definition eqShop (x y : Shop) := x=y.
Definition either (p q : Prop) := p \/ q.
Definition catalog (x : Shop) :=
  match x with
  | names => [1; 2; 5; 7; 8; 10; 11; 13; 16; 19; 21; 25; 32; 34; 35; 43; 46; 47; 48; 50; 54; 55; 57; 59]
  | quotes => [0; 4; 29; 31; 39; 42; 45; 62; 67]
  | printer => [6; 9; 17; 20; 30; 33; 38; 60]
  | quota => [9; 15; 17; 20; 24; 38; 40; 43; 49; 61]
  | lamp => [3; 12; 14; 22; 23; 26; 36; 56; 65]
  | marks => [17; 18; 27; 37; 41; 44; 58; 64; 66]
  | last => [4; 16; 28; 51; 52; 53; 63; 68]
  end.
Definition palette (x : Shop) :=
  match x with
  | names => 1
  | quotes => 1
  | printer => 1
  | quota => 0
  | lamp => 0
  | marks => 2
  | last => 0
  end.
Definition lookup (k : nat) (xs : list nat) := existsb (Nat.eqb k) xs.
Definition intersects (xs ys : list nat) := existsb (fun k => lookup k ys) xs.
Definition matchOnly (t : Book) (f : Mark) (k label : nat) (x : Shop) :=
  filter (fun y => lookup k (t y) && sameN (f y) label)
    [names;quotes;printer;quota;lamp;marks;last] = [x].

Definition Readable : Book -> Mark -> Prop :=
fun t code => allShop (fun x => allN (fun k => implies (eqB (lookup k (t x)) lit)
  (matchOnly t code k (code x) x)))
.

Definition Separates : Book -> Mark -> Prop :=
fun t code => allShop (fun x => allShop (fun y =>
  implies (eqB (intersects (t x) (t y)) lit)
    (implies (eqN (code x) (code y)) (eqShop x y))))
.

Definition Budget : nat -> Mark -> Prop :=
fun slots code => allShop (fun x => ltN (code x) slots)
.

Definition FitsBook : nat -> Prop :=
fun slots => someMark (fun code => both (Budget slots code) (Readable catalog code))
.

Definition ReadLaw : Prop :=
allBook (fun t => allMark (fun code => iffP (Readable t code) (Separates t code)))
.

Definition ColorLaw : Prop :=
both (Budget three palette) (Readable catalog palette)
.

Definition PriceLaw : Prop :=
allN (fun slots => iffP (FitsBook slots) (leN three slots))
.

Definition BitsLaw : Prop :=
both (FitsBook (power two)) (deny (FitsBook (power one)))
.

Definition Owner : nat -> nat -> nat -> nat -> Prop :=
fun n i j x => both (ltN i j) (both (ltN j n) (either (eqN x i) (eqN x j)))
.

Definition Consistent : nat -> (nat -> nat) -> Prop :=
fun n tag => allN (fun i => allN (fun j => allN (fun x => allN (fun y =>
  implies (Owner n i j x) (implies (Owner n i j y)
    (implies (eqN (tag x) (tag y)) (eqN x y)))))))
.

Definition EdgeLaw : Prop :=
allN (fun n => allMap (fun code => iffP (Consistent n code) (Separate n code)))
.

Definition LocalCode : nat -> nat -> bool :=
fun i x => sameN x i
.

Definition LocalLaw : Prop :=
allN (fun n => allN (fun i => allN (fun j => allN (fun x => allN (fun y =>
  implies (Owner n i j x) (implies (Owner n i j y)
    (implies (eqB (LocalCode i x) (LocalCode i y)) (eqN x y))))))))
.

Definition NecessityLaw : Prop :=
allN (fun n => allN (fun i => allN (fun j => implies (ltN i j) (implies (ltN j n)
  (both (both (Owner n i j i) (Owner n i j j)) (neN i j))))))
.

Definition GlobalLaw : Prop :=
allN (fun n => allN (fun slots =>
  iffP (someMap (fun code => both (Fits n slots code) (Consistent n code))) (leN n slots)))
.

Lemma lookup_in k xs : lookup k xs = true <-> In k xs.
Proof.
  unfold lookup. rewrite existsb_exists. split.
  - intros [i [mem eq]]. apply Nat.eqb_eq in eq. now subst i.
  - intro mem. exists k. split;[exact mem|apply Nat.eqb_refl].
Qed.

Lemma overlap xs ys :
  intersects xs ys=true <-> exists k, lookup k xs=true /\ lookup k ys=true.
Proof.
  unfold intersects. rewrite existsb_exists. split; intros [k [m e]]; exists k;split;try assumption.
  - apply lookup_in. assumption.
  - now apply lookup_in.
Qed.

Lemma exact_pick t f x k (seen : lookup k (t x)=true) (h : Separates t f) :
  matchOnly t f k (f x) x.
Proof.
  assert (test : forall y, (lookup k (t y) && sameN (f y) (f x)) = true <-> y=x).
  { intro y. rewrite andb_true_iff. unfold sameN. rewrite Nat.eqb_eq. split.
    - intros [m e]. exact (h y x (proj2 (overlap _ _) (ex_intro _ k (conj m seen))) e).
    - intros ->. auto. }
  assert (yes : (lookup k (t x) && sameN (f x) (f x))=true) by now apply test.
  assert (no : forall y, y<>x -> (lookup k (t y) && sameN (f y) (f x))=false).
  { intros y ne. apply not_true_is_false. rewrite test. assumption. }
  unfold matchOnly. cbn [filter].
  destruct x; rewrite yes; repeat (rewrite no by discriminate); reflexivity.
Qed.

Theorem read_law : ReadLaw.
Proof.
  intros t f. split.
  - intros x i j m e. destruct (proj1 (overlap _ _) m) as [k [u v]].
    pose proof (x i k u) as a. pose proof (x j k v) as b.
    unfold matchOnly in a,b. unfold eqN in e. rewrite e in a.
    pose proof (eq_trans (eq_sym a) b) as eq. now injection eq.
  - intros h x k a. exact (exact_pick _ _ _ _ a h).
Qed.

Theorem color_law : ColorLaw.
Proof.
  split.
  - intro x. unfold ltN,three. destruct x; cbn [palette];lia.
  - apply (proj2 (read_law _ _)). intros x y h e.
    destruct x,y; first [reflexivity | discriminate e | discriminate h].
Qed.

Theorem price_law : PriceLaw.
Proof.
  intro slots. split.
  - intros [f [b h]]. pose proof (proj1 (read_law _ _) h) as e.
    assert (a : f printer<>f quota) by (intro k;pose proof (e printer quota eq_refl k); discriminate).
    assert (c : f printer<>f marks) by (intro k;pose proof (e printer marks eq_refl k); discriminate).
    assert (d : f quota<>f marks) by (intro k;pose proof (e quota marks eq_refl k); discriminate).
    pose proof (b printer). pose proof (b quota). pose proof (b marks).
    unfold ltN,leN,three in *. lia.
  - intro h. exists palette. split; [|exact (proj2 color_law)].
    intro x. exact (Nat.lt_le_trans _ _ _ (proj1 color_law x) h).
Qed.

Theorem bits_law : BitsLaw.
Proof.
  split.
  - apply (proj2 (price_law _)). change (3<=4). lia.
  - intro h. pose proof (proj1 (price_law _) h) as b. change (3<=2) in b. lia.
Qed.

Theorem edge_law : EdgeLaw.
Proof.
  intros n f. split.
  - intros h x y hx hy e.
    destruct (Nat.lt_trichotomy x y) as [lt|[same|gt]].
    + exact (h x y x y (conj lt (conj hy (or_introl eq_refl)))
          (conj lt (conj hy (or_intror eq_refl))) e).
    + exact same.
    + exact (h y x x y (conj gt (conj hx (or_intror eq_refl)))
          (conj gt (conj hx (or_introl eq_refl))) e).
  - intros h i j x y a b e. apply h;try assumption;
      unfold Owner,ltN,eqN,both,either in *;lia.
Qed.

Theorem local_law : LocalLaw.
Proof.
  intros n i j x y a b e.
  assert (d : x=i <-> y=i).
  { unfold eqB,LocalCode,sameN in e. rewrite <- !Nat.eqb_eq. now rewrite e. }
  unfold Owner,both,either,eqN in *. lia.
Qed.

Theorem necessity_law : NecessityLaw.
Proof.
  intros n i j a b. unfold Owner,both,either,eqN,ltN,neN in *. lia.
Qed.

Theorem global_law : GlobalLaw.
Proof.
  intros n slots. split.
  - intros [code [space h]]. apply (proj1 (capacity_law _ _)).
    exists code. split; [exact space|].
    exact (proj2 (label_law _ _) (proj1 (edge_law _ _) h)).
  - intro h. destruct (proj2 (capacity_law _ _) h) as [code [space e]].
    exists code. split; [exact space|].
    exact (proj2 (edge_law _ _) (proj1 (label_law _ _) e)).
Qed.
