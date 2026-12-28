(* Adjacent sibling patterns may be replaced by their parent. The new
   record is used for its label alone. No new polynomial test is assumed. *)
From Stdlib Require Import List Arith ZArith Lia.
Require Import PolynomialRows SplitRows StripeCell CleanList SortEnds
   AnyStart WholeBook FourSites.
Import ListNotations.
Open Scope Z_scope.

Definition detected us k := exists u,In u us /\ fits (label u) k.
Definition parent u :=
  checkAt (cell (word (label u)) (Nat.pred (width (label u)))) 0 0 0 0 0 0.
Definition paired u v :=
  let b:=word (label u) in let d:=width (label u) in
  let p:=bits (Nat.pred d) in
    (Nat.ltb O d && Nat.eqb d (width (label v)) &&
      (b <? p) && (word (label v) =? b+p))%bool.

Lemma exact_bit x d b : 0<=b<bits d ->
    (x mod bits d=b <-> x mod bits (S d)=b \/ x mod bits (S d)=b+bits d).
Proof.
  intro L. rewrite (coarse x d (S d) ltac:(lia)). set (y:=x mod bits (S d)).
  assert (B:0<=y<2*bits d) by
    (rewrite <-twice;apply Z.mod_pos_bound,positive).
  destruct (Z.lt_ge_cases y (bits d)).
  - rewrite Z.mod_small by lia. lia.
  - replace (y mod bits d) with (y-bits d) by
       (apply (Z.mod_unique_pos _ _ 1);lia). lia.
Qed.
Lemma merge u v : usable u -> usable v -> paired u v=true ->
  usable (parent u) /\ forall k, fits (label (parent u)) k <-> fits (label u) k \/ fits (label v) k.
Proof.
  intros [[A L] H] [_ G] T. unfold paired in T.
  rewrite !Bool.andb_true_iff,Nat.ltb_lt,Nat.eqb_eq,Z.ltb_lt,Z.eqb_eq in T.
  destruct T as [[[P D] S0] F].
  assert (E:forall k, fits (label (parent u)) k <-> fits (label u) k \/ fits (label v) k).
  { intro k. unfold fits,parent;cbn [width label word].
    rewrite F,<-D. destruct (width (label u));[lia|]. apply exact_bit;auto. }
  split;[split|exact E].
  - unfold parent;cbn [width label word]. lia.
  - intros k K. apply E in K as [K|K];auto.
Qed.

Fixpoint fold (us:list Fact) :=
  match us with
  | []=>[]
  | u::l=>match fold l with
     | []=>[u]
     | v::s=>if paired u v then parent u::s else u::v::s
     end
  end.

Lemma combine us : Forall usable us ->
   Forall usable (fold us) /\ forall k,detected (fold us) k <-> detected us k.
Proof.
  induction us as [|u us IH];intro U;[cbn;tauto|].
  apply Forall_cons_iff in U as [P S0]. destruct (IH S0) as [T E].
  assert (B:forall k,detected (u::fold us) k<->detected (u::us) k).
  { intro k. specialize (E k). unfold detected in *. cbn [In] in *. firstorder subst;auto. }
  clear E. cbn [fold]. destruct (fold us) as [|v l].
  - split;[constructor;auto|exact B].
  - destruct (paired u v) eqn:M;[|split;[constructor;auto|exact B]].
    apply Forall_cons_iff in T as [V Q].
    destruct (merge u v P V M) as [W Z0].
    split;[constructor;auto|]. intro k. rewrite <-B.
    specialize (Z0 k). unfold detected. cbn [In]. split.
    + intros [x [[<-|X] F]].
      * apply Z0 in F as [F|F];[exists u|exists v];auto.
      * exists x;auto.
    + intros [x [[<-|[<-|X]] F]];[exists (parent u)|exists (parent u)|exists x];tauto.
Qed.

Definition packed := fold (fold (fold selected)).
Theorem reduced : Forall usable packed /\ forall k,detected packed k <-> detected selected k.
Proof.
  destruct (combine selected (originals _ certified)) as [X A].
  destruct (combine _ X) as [Y B]. destruct (combine _ Y) as [Z0 C].
  split;[exact Z0|]. intro k. exact (iff_trans (C k) (iff_trans (B k) (A k))).
Qed.
Theorem data :
  in_order 83 0 packed=true /\ money 83 packed=M /\ length packed=831%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
