From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import IntegerForms CommonCut.
Open Scope nat_scope.

Definition spaced n gap (w:nat->nat) :=
  forall i j, i<j -> j<=n -> 2*w i+gap<w j.

(* The input for a single normalized curve consists of the earlier
   leading-coefficient obstruction and the persistence of each reading.
   The order, input point and starting cut can vary with the width. *)
Definition onCurve n gap (live:nat->Prop) :=
  exists (P:nat->Form) (head:nat->Z) (debt:nat->nat) (start:nat),
   (forall k, shape n (head k) (P k)) /\
   (forall k, start<=k -> ~(two (debt k)|head k)%Z) /\
   (forall m, live m -> exists h, m<=h+gap /\ h<=2*m /\
       exists B, forall k, B<=k -> reads n (debt k) (P k) h).

Lemma finite_choices (R:nat->nat->Prop) n
   (each:forall i, i<=n -> exists h, R i h) :
   exists f, forall i, i<=n -> R i (f i).
Proof.
  induction n.
  - destruct (each 0 ltac:(lia)) as [h chosen].
    exists (fun _=>h). intros i low. replace i with 0 by lia;assumption.
  - destruct (IHn ltac:(intros;apply each;lia)) as [g all].
    destruct (each (S n) ltac:(lia)) as [h chosen].
    exists (fun i=>if Nat.eq_dec i (S n) then h else g i).
    intros i bound. destruct (Nat.eq_dec i (S n));[subst;assumption|apply all;lia].
Qed.

Lemma one_limit (R:nat->nat->Prop) n
    (each:forall i, i<=n -> exists B, forall k, B<=k -> R i k) :
    exists B, forall k, B<=k -> forall i, i<=n -> R i k.
Proof.
  induction n.
  - destruct (each 0 ltac:(lia)) as [B h]. exists B.
    intros k hi i low. replace i with 0 by lia;auto.
  - destruct (IHn ltac:(intros;apply each;lia)) as [B all].
    destruct (each (S n) ltac:(lia)) as [C final].
    exists (Nat.max B C). intros k hi i low.
    destruct (Nat.eq_dec i (S n)) as [eq|ne]; [subst i;apply final|apply all];lia.
Qed.

(* Choose one cut above all n+1 requests and the leading-coefficient
   threshold. This argument uses no principle of infinite choice. *)
Theorem spaced_out n gap live w (env:onCurve n gap live) (far:spaced n gap w) :
    ~ (forall j, j<=n -> live (w j)).
Proof.
  intro all. destruct env as [P [head [debt [start [degree [bad points]]]]]].
  pose (R:=fun j h=>w j<=h+gap /\ h<=2*w j /\
       exists B, forall k, B<=k -> reads n (debt k) (P k) h).
  destruct (finite_choices R n ltac:(intros;apply points;auto)) as [f cf].
  pose (h:=fun i=>if le_dec i n then f i else f n+(i-n)).
  assert (agree:forall i, i<=n -> h i=f i).
  { intros i hi. unfold h. destruct (le_dec i n);[reflexivity|lia]. }
  assert (strict:forall i j, i<j -> j<=n -> f i < f j).
  { intros i j up high. pose proof (far i j up high).
    destruct (cf i ltac:(lia)) as [_ [low _]].
    destruct (cf j high) as [top _]. lia. }
  assert (inc:rising h).
  { intros i j up. unfold h.
    destruct (le_dec i n);destruct (le_dec j n).
    - apply strict;lia.
    - destruct (Nat.eq_dec i n);[subst i;lia|].
      pose proof (strict i n ltac:(lia) ltac:(lia));lia.
    - lia.
    - lia. }
  pose (readsAt:=fun i k=>reads n (debt k) (P k) (h i)).
  assert (later:forall i, i<=n -> exists B, forall k, B<=k -> readsAt i k).
  { intros i hi. unfold readsAt. rewrite agree by assumption.
    exact (proj2 (proj2 (cf i hi))). }
  destruct (one_limit _ _ later) as [B together].
  set (k:=Nat.max start B).
  apply (bad k ltac:(unfold k;lia)).
  exact (leading n _ _ _ h (degree k) inc (together k ltac:(unfold k;lia))).
Qed.
