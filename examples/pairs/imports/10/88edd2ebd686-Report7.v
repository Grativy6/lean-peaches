From Stdlib Require Import ZArith Lia Bool List.
Require Import SevenDesk Cases7 SharedFault.
Require CutPairs.
Import ListNotations.
Open Scope nat_scope.

Inductive example := rivalRows | sameShape | sameAnswer.
Definition incoming e :=
  match e with rivalRows=>received | sameShape=>porch | sameAnswer=>equalQ end.
Definition last e : Z :=
  match e with rivalRows=>797%Z | sameShape=>783%Z | sameAnswer=>765%Z end.
Definition actual e b :=
  match e with rivalRows=>rival b | sameShape=>porch | sameAnswer=>equalQ end.
Definition trail e :=
  match e with
  | rivalRows=>[false;false;false]
  | sameShape=>[false;true;true]
  | sameAnswer=>[false;true;false]
  end.
Definition intact e b :=
  match e with rivalRows=>false | sameShape=>b | sameAnswer=>true end.
Definition admits e n b y :=
  fits (incoming e) (last e) (firstn n (trail e)) (repeat b n) b y.
Definition survives e n b :=
  match e with
  | rivalRows=>n=0 \/ b=false
  | sameShape=>n<=1 \/ b=true
  | sameAnswer=>n<=2 \/ b=false
  end.

Theorem available e b : possible (incoming e) (last e) b (actual e b).
Proof.
  destruct e;[apply allowed| |];split;[apply CutPairs.balanced|left;intro;reflexivity|
    apply CutPairs.balanced|left;intro;reflexivity].
Qed.

Theorem real e b : CutPairs.realized (actual e b).
Proof.
  destruct vectors as [a [l h]].
  destruct e,b;first [exact a|exact l|exact h].
Qed.

Theorem clean e b : displayed (incoming e) (last e) b (actual e b) <-> intact e b=true.
Proof.
  destruct e,b;try (split;[intro;reflexivity|intro;split;[intro;reflexivity|reflexivity]]).
  - split;[intros [s _];specialize (s p);discriminate|discriminate].
  - split;[intros [s _];specialize (s ab);discriminate|discriminate].
  - split;[intros [_ a];discriminate|discriminate].
Qed.

Theorem costs e n b (bound:n<=3) :
    length (firstn n (trail e))=length (repeat b n) /\
    errors (firstn n (trail e)) (repeat b n)<=1 /\
    (0<errors (firstn n (trail e)) (repeat b n) -> intact e b=true) <-> survives e n b.
Proof.
  destruct n as [|[|[|[|n]]]];try lia.
  all: destruct e,b;cbn;intuition (try discriminate;lia).
Qed.

Theorem matrix e n b y (bound:n<=3) : admits e n b y <-> survives e n b /\ same y (actual e b).
Proof.
  pose proof (available e b) as h.
  split.
  - intros [ok [l [t d]]]. pose proof (unique _ _ _ _ _ ok h) as eq.
    split;[|exact eq]. apply (proj1 (costs _ _ _ bound)). split;[assumption|]. split;[assumption|].
    intro pay. apply clean. destruct (d pay) as [s q]. split.
    + intro i. now rewrite s,eq.
    + unfold answer in *. now rewrite <- (same_read _ _ _ eq).
  - intros [w eq]. destruct (proj2 (costs _ _ _ bound) w) as [l [i u]].
    split.
    + split;[rewrite (same_total _ _ eq);exact (proj1 h)|].
      destruct (proj2 h) as [a|[q [j z]]].
      * left. intro k. rewrite eq. exact (a k).
      * right. split;[now rewrite (same_read _ _ _ eq)|].
        exists j. intros k other. rewrite eq. exact (z _ other).
    + split;[assumption|]. split;[assumption|].
      intro pay. destruct (proj2 (clean _ _) (u pay)) as [s q]. split.
      * intro j. now rewrite eq.
      * unfold answer in *. now rewrite (same_read _ _ _ eq).
Qed.

Definition allShapes g := forall x q b c y z,
  possible x q b y -> possible x q c z -> read g y=read g z -> geometry y z.

Theorem test g : allShapes g <-> CutPairs.protects g.
Proof.
  split.
  - intros h x q b c y z _ _. exact (h x q b c y z).
  - intros ok x q b c y z a h e i _. apply (match_check _ _ _ _ _ _ _
      (proj1 (CutPairs.exactly g) ok) a h (fun _=>e)).
Qed.

Theorem key :
    read (mark 1 (-2) (-2) 3) porch=233%Z /\
    read (mark 1 (-2) (-2) 3) dust=229%Z.
Proof. split;reflexivity. Qed.
