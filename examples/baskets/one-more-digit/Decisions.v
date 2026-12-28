From Stdlib Require Import ZArith Reals Lra Lia Bool List.
Require Import Guard Sweep BandCases Tilt Limit Agreement.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Inside := (inside R Rle IZR).
Local Abbreviation Fits := (inBand R Rle IZR).
Local Abbreviation Locus := (Guard.Certified R 0 Rplus Rmult Rminus Rlt).
Local Abbreviation turn := (Guard.turn R Rmult Rminus).
Local Abbreviation lead := (Guard.lead R Rmult Rminus).
Open Scope Z_scope.

Definition Deck := (XY Zed*(XY Zed*(XY Zed*(XY Zed*XY Zed))))%type.
Definition Book := list Deck.
Definition deck (a b c d e:XY Zed) : Deck := (a,(b,(c,(d,e)))).
Definition pick0 (a : Deck) := fst (a).
Definition pick1 (a : Deck) := fst (snd (a)).
Definition pick2 (a : Deck) := fst (snd (snd (a))).
Definition pick3 (a : Deck) := fst (snd (snd (snd (a)))).
Definition pick4 (a : Deck) := snd (snd (snd (snd (a)))).
Definition equalZ := Z.eqb.
Definition belowZ := Z.ltb.
Definition atleastZ := Z.leb.
Definition joinB := andb.
Definition orElseB := orb.
Definition bitI (n m:Zed) : Zed := if Z.eqb n m then 1 else 0.
Definition quads (ls:list (XY Zed)) (f:XY Zed -> Book) := flat_map f ls.
Definition keepTwo (k n u sense:Zed) : list Zed :=
  if Z.eqb (n-k*u) (k*sense) then [n+sense;n] else [n+sense].
Definition squareChoices (l h:list Zed) :=
  flat_map (fun a => map (fun b => pairI a b) h) l.
Definition singleCard (g:Deck) : Book := [g].
Definition allCards (f:Deck -> bool) (l:Book) := forallb f l.
Definition anyCards (f:Deck -> bool) (l:Book) := existsb f l.
Definition total (f:Deck -> bool) (l:Book) : nat := length (filter f l).
Definition size (l:Book) : nat := length l.

Definition plans (k : Zed) (o f : XY Zed) (w : Zed) :=
  squareChoices (keepTwo k (zx f) (zx o) w) (keepTwo k (zy f) (zy o) (0-w)).

Definition book (k : Zed) (o f : Deck) :=
  quads (plans k (pick0 o) (pick0 f) 1) (fun p0 =>
  quads (plans k (pick1 o) (pick1 f) (-1)) (fun p1 =>
  quads (plans k (pick2 o) (pick2 f) 1) (fun p2 =>
  quads (plans k (pick3 o) (pick3 f) (-1)) (fun p3 =>
  quads (plans k (pick4 o) (pick4 f) 1) (fun p4 =>
  singleCard (deck p0 p1 p2 p3 p4)))))).

Definition paid (f u : XY Zed) :=
  bitI (zx f) (zx u) + bitI (zy f) (zy u).

Definition cost (f u : Deck) :=
  paid (pick0 f) (pick0 u) +
  paid (pick1 f) (pick1 u) +
  paid (pick2 f) (pick2 u) +
  paid (pick3 f) (pick3 u) +
  paid (pick4 f) (pick4 u).

Definition soundFile (f : Deck) :=
  steady (pick0 f) (pick1 f) (pick2 f) (pick3 f) (pick4 f).

Definition betweenB (a b : Zed) :=
  joinB (belowZ (a-2) b) (belowZ b (a+2)).

Definition touchB (f u : XY Zed) :=
  joinB (betweenB (zx f) (zx u)) (betweenB (zy f) (zy u)).

Definition withinB (f u : Deck) :=
  joinB (touchB (pick0 f) (pick0 u)) (joinB (touchB (pick1 f) (pick1 u)) (joinB (touchB (pick2 f) (pick2 u)) (joinB (touchB (pick3 f) (pick3 u)) (touchB (pick4 f) (pick4 u))))).

Definition negativeLead (u : Deck) :=
  belowZ (heightZ (pick0 u) (pick1 u) (pick2 u) (pick3 u) (pick4 u)) 0.

Definition negativeDelta (u : Deck) :=
  belowZ (discZ (pick0 u) (pick1 u) (pick2 u) (pick3 u) (pick4 u)) 0.

Definition lowerOK (f : Deck) (price : Zed) (u : Deck) :=
  joinB (withinB f u) (orElseB (joinB (negativeLead u) (atleastZ price (cost f u))) (negativeDelta u)).

Definition upperOK (f : Deck) (price : Zed) (u : Deck) :=
  joinB (withinB f u) (joinB (negativeLead u) (equalZ (cost f u) price)).

Definition bothOK (f : Deck) (price : Zed) (l : Book) :=
  joinB (allCards (lowerOK f price) l) (anyCards (upperOK f price) l).
Definition Wins (f u:Deck) := Certain (pick0 f) (pick1 f) (pick2 f) (pick3 f) (pick4 f) (pick0 u) (pick1 u) (pick2 u) (pick3 u) (pick4 u).
Definition Allows (f u:Deck) := Rival (pick0 f) (pick1 f) (pick2 f) (pick3 f) (pick4 f) (pick0 u) (pick1 u) (pick2 u) (pick3 u) (pick4 u).
Theorem inside_law {f u:Deck} (h:withinB f u=true) :
    admissible (pick0 f) (pick1 f) (pick2 f) (pick3 f) (pick4 f) (pick0 u) (pick1 u) (pick2 u) (pick3 u) (pick4 u).
Proof.
 unfold withinB,touchB,betweenB,joinB,belowZ in h. repeat rewrite Bool.andb_true_iff in h.
 repeat rewrite Z.ltb_lt in h. exact h.
Qed.

Definition Answer (f:Deck) (p:Zed) (l:Book) :=
    (forall u, In u l -> (Wins f u /\ p<=cost f u) \/ Allows f u) /\
    (exists u, In u l /\ Wins f u /\ cost f u=p).

Definition Price (f:Deck) (p:Zed) (l:Book) :=
    (forall u, In u l -> Wins f u -> p<=cost f u) /\
    (exists u, In u l /\ Wins f u /\ cost f u=p).

Theorem answer_law {f:Deck} {p:Zed} {l:Book} (s:soundFile f) (ok:bothOK f p l=true) :
    Answer f p l.
Proof.
  unfold bothOK,allCards,anyCards,joinB in ok. apply Bool.andb_true_iff in ok.
  destruct ok as [g h]. rewrite forallb_forall in g. apply existsb_exists in h. split.
  - intros u hu. specialize (g u hu).
    unfold lowerOK,joinB,orElseB,negativeLead,negativeDelta,belowZ,atleastZ in g.
    rewrite !Bool.andb_true_iff, Bool.orb_true_iff, Bool.andb_true_iff in g.
    destruct g as [t [[w e]|r]].
    + left. apply Z.ltb_lt in w. apply Z.leb_le in e.
      exact (conj (certain_law s (inside_law t) w) e).
    + right. apply Z.ltb_lt in r. exact (rival_law s (inside_law t) r).
  - destruct h as [u [hu t]].
    unfold upperOK,joinB,negativeLead,belowZ,equalZ in t.
    rewrite !Bool.andb_true_iff, Z.ltb_lt, Z.eqb_eq in t.
    destruct t as [a [b c]]. exists u. exact (conj hu (conj (certain_law s (inside_law a) b) c)).
Qed.

Theorem price_law {f:Deck} {p:Zed} {l:Book} (g:Answer f p l) : Price f p l.
Proof.
  split. 2:exact (proj2 g).
  intros u hu h. destruct (proj1 g u hu) as [[a b]|r].
  - exact b.
  - elim (conflict_law r h).
Qed.

Theorem selection_law {f:Deck} {p:Zed} {l:Book} (g:Answer f p l) {u:Deck} (hu:In u l):
    Wins f u <-> ~ Allows f u.
Proof.
  split.
  - intros a b. exact (conflict_law b a).
  - intro h. destruct (proj1 g u hu) as [[a b]|r]. exact a. elim (h r).
Qed.

Theorem exact_law {f:Deck} {p:Zed} {l:Book} (s:soundFile f)
    (ok:bothOK f p l=true) {u:Deck} (h:In u l) :
    Wins f u <-> negativeLead u=true.
Proof.
  unfold bothOK,allCards,joinB in ok. apply Bool.andb_true_iff in ok.
  destruct ok as [g _]. rewrite forallb_forall in g. specialize (g u h).
  unfold lowerOK,joinB,orElseB in g. rewrite Bool.andb_true_iff,Bool.orb_true_iff,Bool.andb_true_iff in g.
  destruct g as [t b]. split.
  - intro a. destruct b as [[w _]|r]. exact w.
    unfold negativeDelta,belowZ in r. apply Z.ltb_lt in r. elim (conflict_law (rival_law s (inside_law t) r) a).
  - unfold negativeLead,belowZ. rewrite Z.ltb_lt. exact (certain_law s (inside_law t)).
Qed.
