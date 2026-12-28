(* Translate the local information into the numerical price.
   Rows are indexed from zero and represent multipliers 1 through 2^(m/3).
   Neither the bound on the total nor a balanced layout is an input. *)
From Stdlib Require Import Arith PeanoNat Lia.
Require Import RoundPrice.

Definition gap (count:Row) b := b-count b.
Definition extra (count:Row) b m t :=
  (gap count (b+2^m*t)-gap count b)/2.
Definition moved (count:Row) b m := fun i => extra count b m (S i).
Definition width (count:Row) b := count b-(b mod 2).
Definition columns b := 3*b-1.
Definition span m := 2^(m/3).
Definition eventually (p:nat->Prop) := exists m0, forall m, m0<=m -> p m.

Definition accounting c b m (a:Table) :=
  (forall i, i<span m -> exists q,
    gap c (b+2^m*(S i))=gap c b+2*q /\ q<=bill (width c b) (a i)) /\
  (forall i, i<span m -> forall j, j<width c b -> a i j<=1) /\
  (forall j, j<width c b -> load a (span m) j <= Nat.max 2 (3*b)-1).
Definition inputs c := c 0=0 /\ forall b, eventually (fun m=>exists a,accounting c b m a).

Lemma charge c b m a (h:accounting c b m a) i (lt:i<span m) :
    gap c (b+2^m*(S i))=gap c b+2*moved c b m i /\
    moved c b m i<=bill (width c b) (a i).
Proof.
  destruct (proj1 h i lt) as [q [eq low]]. unfold moved,extra.
  rewrite eq. replace (gap c b+2*q-gap c b) with (q*2) by lia.
  rewrite Nat.div_mul by lia. split;lia.
Qed.

Theorem original c (given:inputs c) b :
  eventually (fun m=>
    (forall t, t<=span m -> gap c (b+2^m*t)=gap c b+2*extra c b m t /\
                           extra c b m t<=width c b) /\
    price (span m) (width c b) (columns b) (moved c b m)).
Proof.
  destruct given as [zero rule]. destruct (rule b) as [base all].
  exists base. intros m large. destruct (all m large) as [a info].
  assert (top:forall j, j<width c b -> load a (span m) j<=columns b).
  { intros j hj. pose proof (proj2 (proj2 info) j hj).
    unfold columns. destruct b.
    - unfold width in hj;rewrite zero in hj;lia.
    - lia. }
  assert (pr:price (span m) (width c b) (columns b) (moved c b m)).
  { apply covered with (a:=a);[exact (proj1 (proj2 info))| |exact top].
    intros i hi. exact (proj2 (charge c b m a info i hi)). }
  split;[|exact pr].
  intros [|i] ht.
  - unfold extra. rewrite Nat.mul_0_r,Nat.add_0_r,Nat.sub_diag. cbn. lia.
  - exact (conj (proj1 (charge c b m a info i ht)) (proj1 pr i ht)).
Qed.
