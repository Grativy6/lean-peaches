From Stdlib Require Import ZArith Reals Lra Lia Bool List.
Require Import Guard Sweep BandCases Tilt Limit Agreement Decisions Windows Run7to11 Run8to11 Run9to11 Run10to11.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Inside := (inside R Rle IZR).
Local Abbreviation Fits := (inBand R Rle IZR).
Local Abbreviation Locus := (Guard.Certified R 0 Rplus Rmult Rminus Rlt).
Local Abbreviation turn := (Guard.turn R Rmult Rminus).
Local Abbreviation lead := (Guard.lead R Rmult Rminus).
Open Scope Z_scope.

Definition invertB := negb.

Definition middle1 (f u : Deck) :=
  bitI (zy (pick1 f)) (zy (pick1 u)).

Definition middle2 (f u : Deck) :=
  bitI (zy (pick2 f)) (zy (pick2 u)).

Definition middle3 (f u : Deck) :=
  bitI (zy (pick3 f)) (zy (pick3 u)).

Definition kept (f u : Deck) :=
  middle1 f u + middle2 f u + middle3 f u.

Definition floorOK (f : Deck) (higher : Zed) (u : Deck) :=
  orElseB (equalZ (kept f u) 3) (joinB (equalZ (kept f u) 2) (atleastZ higher (cost f u))).

Definition budgetB (f : Deck) (higher : Zed) (u : Deck) :=
  orElseB (invertB (negativeLead u)) (floorOK f higher u).

Definition payB (f : Deck) (higher : Zed) (u : Deck) :=
  joinB (negativeLead u) (equalZ (cost f u) higher).

Definition choice1 (f : Deck) (higher : Zed) (u : Deck) :=
  joinB (payB f higher u) (equalZ (middle1 f u) 0).

Definition choice2 (f : Deck) (higher : Zed) (u : Deck) :=
  joinB (payB f higher u) (equalZ (middle2 f u) 0).

Definition choice3 (f : Deck) (higher : Zed) (u : Deck) :=
  joinB (payB f higher u) (equalZ (middle3 f u) 0).

Definition threeB (f : Deck) (higher : Zed) (l : Book) :=
  joinB (allCards (budgetB f higher) l)
  (joinB (anyCards (choice1 f higher) l) (joinB (anyCards (choice2 f higher) l) (anyCards (choice3 f higher) l))).

Definition MiddleLaw (f:Deck) (h:Zed) (l:Book) :=
  (forall u, In u l -> Wins f u -> (kept f u=3 \/ (kept f u=2 /\ h<=cost f u))) /\
  (exists u, In u l /\ Wins f u /\ cost f u=h /\ middle1 f u=0) /\
  (exists u, In u l /\ Wins f u /\ cost f u=h /\ middle2 f u=0) /\
  (exists u, In u l /\ Wins f u /\ cost f u=h /\ middle3 f u=0).

Theorem middle_law {f:Deck} {h:Zed} {l:Book}
    (oracle:forall u, In u l -> (Wins f u <-> negativeLead u=true)) (g:threeB f h l=true):
    MiddleLaw f h l.
Proof.
  unfold threeB,joinB,anyCards,allCards in g.
  rewrite !Bool.andb_true_iff, !existsb_exists, forallb_forall in g.
  destruct g as [b [[a [a0 a1]] [[c [c0 c1]] [d [d0 d1]]]]].
  split.
  - intros u hu hW. specialize (b u hu). apply (oracle u hu) in hW.
    unfold budgetB,orElseB,invertB,floorOK,equalZ,joinB,atleastZ in b.
    rewrite hW in b. rewrite Bool.orb_false_l, Bool.orb_true_iff, Bool.andb_true_iff, !Z.eqb_eq, Z.leb_le in b. exact b.
  - unfold choice1,payB,joinB,equalZ in a1. unfold choice2,payB,joinB,equalZ in c1.
    unfold choice3,payB,joinB,equalZ in d1.
    rewrite !Bool.andb_true_iff,!Z.eqb_eq, <- (oracle a a0) in a1.
    rewrite !Bool.andb_true_iff,!Z.eqb_eq, <- (oracle c c0) in c1.
    rewrite !Bool.andb_true_iff,!Z.eqb_eq, <- (oracle d d0) in d1.
    split. exists a. tauto. split. exists c. tauto. exists d. tauto.
Qed.

Theorem keep_7 : threeB r7to11Fine 7 r7to11Book = true.
Proof. vm_compute. reflexivity. Qed.
Theorem price_7 : MiddleLaw r7to11Fine 7 r7to11Book.
Proof. exact (middle_law (@r7to11_choose) keep_7). Qed.

Theorem keep_8 : threeB r8to11Fine 7 r8to11Book = true.
Proof. vm_compute. reflexivity. Qed.
Theorem price_8 : MiddleLaw r8to11Fine 7 r8to11Book.
Proof. exact (middle_law (@r8to11_choose) keep_8). Qed.

Theorem keep_9 : threeB r9to11Fine 7 r9to11Book = true.
Proof. vm_compute. reflexivity. Qed.
Theorem price_9 : MiddleLaw r9to11Fine 7 r9to11Book.
Proof. exact (middle_law (@r9to11_choose) keep_9). Qed.

Theorem keep_10 : threeB r10to11Fine 5 r10to11Book = true.
Proof. vm_compute. reflexivity. Qed.
Theorem price_10 : MiddleLaw r10to11Fine 5 r10to11Book.
Proof. exact (middle_law (@r10to11_choose) keep_10). Qed.
