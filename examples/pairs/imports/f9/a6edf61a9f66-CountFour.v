(* Summing the four digits can be done before finding their order. *)
From Stdlib Require Import Arith ZArith Lia List.
Require Import FixedCosts MoveTriple ReadIndex Triples DigitPair Routes Walk.
Open Scope nat_scope.

Definition weight (z f g:nat) a :=
   match a with lost=>z | carry _ false=>f | carry _ true=>g | _=>0 end.
Definition cost c l q a z f g i := weight z f g (plan c l q a i).
Definition total4 (w:nat->nat) := w 0+w 1+w 2+w 3.
Lemma all_four c l q a :
  (0<=c<4 /\ 0<=l<4 /\ (q=1 \/ q=3) /\ (a=1 \/ a=3))%Z ->
  (forall i,i<4 -> plan c l q a i<>bad) /\
  (forall z f g, total4 (cost c l q a z f g)=2*z+if (l mod 2 =? 0)%Z then f+g else 0).
Proof.
  intros [C [L [Q U]]].
  assert (V:(c=0 \/ c=1 \/ c=2 \/ c=3)%Z) by lia.
  assert (W:(l=0 \/ l=1 \/ l=2 \/ l=3)%Z) by lia.
  destruct V as [->|[->|[->| ->]]],W as [->|[->|[->| ->]]],Q as [->| ->],U as [->| ->];
    (split;[intros [|[|[|[|i]]]] I;try (solve [vm_compute;discriminate]);lia|
       intros z f g;cbv -[Nat.add Nat.mul];lia]).
Qed.

Fixpoint price t g w (go:bool) :=
  match t with
  | O => w
  | S j => 2*(4^j*g)+if go then price j g w false + price j g w true else 0
  end.

Lemma constant n a : sum n (fun _=>a)=n*a.
Proof. induction n;[easy|]. cbn [sum]. rewrite IHn,Nat.mul_succ_l;lia. Qed.
Lemma read_action b s y t g w f h act :
   rule b s y act ->
   (forall p go, live b (S s) (child y s p) go ->
        budget b (S s) (child y s p) t g w (if go then h else f)) ->
   side_bill b s y t g w (weight (4^t*g) f h act).
Proof.
  destruct act as [| |[|] go|];cbn [rule weight];intros T E.
  - destruct T as [L R]. exists (fun _=>g). split;[|apply constant].
    intros j J. exists missing. split;[apply lose;split;auto|easy].
  - destruct T as [L R]. exists (fun _=>0). split;[|rewrite constant;lia].
    intros j J. exists parted. split;[apply divide;split;auto|easy].
  - destruct T as [L [R H]]. destruct (E _ _ H) as [x [P D]].
    exists x. split;[|destruct go;exact D].
    intros j J. destruct (P _ J) as [v [V W]]. exists v;split;[apply east;[split;auto|exact V]|exact W].
  - destruct T as [L [R H]]. destruct (E _ _ H) as [x [P D]].
    exists x. split;[|destruct go;exact D].
    intros j J. destruct (P _ J) as [v [V W]]. exists v;split;[apply west;[split;auto|exact V]|exact W].
  - contradiction.
Qed.
Theorem account b s y t g w go : live b s y go -> s+t<=41 ->
     budget b s y t g w (price t g w go).
Proof.
  revert b s y go. induction t as [|t I];intros b s y go L H;[apply remaining|].
  destruct (routes _ _ _ _ L ltac:(lia)) as [c [l [q [a [V [E R]]]]]].
  destruct (all_four _ _ _ _ V) as [N T].
  subst go. cbn [price]. rewrite <-T. apply four.
  intros i U. unfold cost. apply read_action;[apply R,N;auto|].
  intros p [|] J;apply I;auto;lia.
Qed.
