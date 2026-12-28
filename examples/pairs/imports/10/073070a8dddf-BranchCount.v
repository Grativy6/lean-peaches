(* A small executable checker. Some c certifies the same count for every
   finer target that agrees at B places. None contributes no evidence. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia Bool.
Require Import PublicCounter TwinLag OddSpacing AddressSum NextSlope.
Require BinaryRows ShiftedRow PolynomialRows SplitRows PriceKit.

Definition value k n := BinaryRows.amount k (Z.of_nat n).
Lemma value_ok k n : value k n=row n (S k).
Proof. unfold value. rewrite ShiftedRow.read_row,BinaryRows.exact_amount. reflexivity. Qed.
Definition even k m n := Z.eqb (value (k-block m) (n+pow m) mod 2)%Z 0.
Lemma even_ok k m n (A:block m<=k) : even k m n=true <-> quiet k m n.
Proof.
  unfold quiet,marker,even. rewrite value_ok,Z.eqb_eq.
  replace (S k-block m) with (S (k-block m)) by lia. reflexivity.
Qed.
Definition edge k m a n v :=
  ((v <=? 2*a) || ((v =? 2*a+1) && even k m n))%bool.
Lemma margin_ok k m a n v (A:block m<=k) :
   edge k m a n v=true <-> margin k m a n v.
Proof.
  unfold edge,margin. now rewrite Bool.orb_true_iff,Bool.andb_true_iff,Nat.leb_le,Nat.eqb_eq,even_ok.
Qed.

Definition close k m B Y a n : option nat :=
  let x:=value k n in let d:=(value k (n+stride m a)-x)%Z in
  let v:=SplitRows.depth d in let w:=Nat.min B (Nat.min (2*a+2) v) in
  if (low w d && negb (low w (x-Y)))%bool then Some 0
  else if (negb (d=?0)%Z && (a<=?v) && (v<=?B) && edge k m a n v)%bool
       then Some (pow (v-a)*score v (x-Y))%nat else None.

Lemma settled k m B Y a n c (A:block m<=k) (L:k<2*block m)
   (H:close k m B Y a n=Some c) b y (P:B<=b) (E:(unit B|y-Y)%Z) :
   count k m a n b y=c.
Proof.
  assert (same:forall w, w<=B -> low w (row n (S k)-y)=low w (row n (S k)-Y)).
  { intros w W. apply low_move.
    replace (row n (S k)-y-(row n (S k)-Y))%Z with (-(y-Y))%Z by ring.
    apply Z.divide_opp_r. eapply Z.divide_trans;[apply (shrink _ B W)|assumption]. }
  unfold close in H. rewrite !value_ok in H.
  change (row (n+stride m a) (S k)-row n (S k))%Z with (slope k m a n) in H.
  set (D:=slope k m a n) in *. set (v:=SplitRows.depth D) in *.
  set (w:=Nat.min B (Nat.min (2*a+2) v)) in *.
  destruct (_ && _)%bool eqn:Q.
  - injection H as <-. rewrite Bool.andb_true_iff,Bool.negb_true_iff in Q.
    apply (reject k m a n w b y L);[unfold w;lia|unfold w;lia|now apply low_spec|].
    now rewrite same by (unfold w;lia).
  - clear Q. destruct (_ && _)%bool eqn:R;[|discriminate].
    injection H as <-. rewrite !Bool.andb_true_iff,Bool.negb_true_iff,Z.eqb_neq,
      !Nat.leb_le,margin_ok in R by exact A.
    destruct R as [[[N V] U] K].
    assert (D0:order v D).
    { destruct (SplitRows.extract D N) as [z Z]. exists z.
      rewrite Z.mul_comm. unfold v,unit. rewrite <- BinaryRows.cast_pow. exact Z. }
    rewrite (contribution k m L a n v b y (conj V (conj K D0)) ltac:(lia)).
    unfold matches,score. now rewrite same.
Qed.

Definition plus (p q:option nat) :=
  match p,q with Some x,Some y=>Some (x+y) | _,_=>None end.
Fixpoint tree k m B Y fuel a n :=
  let done:=close k m B Y a n in
  match fuel,done with
  | S f,None=>plus (tree k m B Y f (S a) n) (tree k m B Y f (S a) (n+stride m a))
  | _,_=>done end.

Lemma split_sum x y c : plus x y=Some c ->
   exists p q,x=Some p /\ y=Some q /\ c=p+q.
Proof.
  destruct x as [p|], y as [q|];try discriminate.
  cbn [plus]. intro E. injection E as <-. exists p,q. auto.
Qed.
Lemma certified k m B Y f (A:block m<=k) (L:k<2*block m) b y
  (P:B<=b) (E:(unit B|y-Y)%Z) :
  forall a n c,a+f<=B -> tree k m B Y f a n=Some c -> count k m a n b y=c.
Proof.
  induction f as [|f ih]; intros a n c F G.
  - exact (settled _ _ _ _ _ _ _ A L G b y P E).
  - cbn [tree] in G. destruct (close k m B Y a n) eqn:C.
    + rewrite G in C. exact (settled _ _ _ _ _ _ _ A L C b y P E).
    + destruct (split_sum _ _ _ G) as (p&q&I&J&->).
      rewrite divide by lia.
      rewrite (ih (S a) n p ltac:(lia) I),(ih (S a) (n+stride m a) q ltac:(lia) J).
      reflexivity.
Qed.

Fixpoint scan k m B Y p :=
  match p with
  | O=>Some 0
  | S j=>plus (scan k m B Y j) (tree k m B Y B 0 j)
  end.
Definition forest k m B Y := scan k m B Y (block m).

Theorem all_rows k m B Y c (M:Nat.log2 k=S m) (A:block m<=k) (L:k<2*block m)
    (H:forest k m B Y=Some c) b y (P:B<=b) (E:(unit B|y-Y)%Z) :
    total k b y=c.
Proof.
  rewrite census with (m:=m) by exact M. unfold forest in H.
  revert H. generalize (block m) as n. intro n. revert c.
  induction n as [|n ih];intros c G.
  - cbn in G. now injection G.
  - cbn [scan] in G. destruct (split_sum _ _ _ G) as (p&q&I&J&->).
    cbn [tally]. rewrite (ih p I).
    rewrite (certified k m B Y B A L b y P E 0 n q ltac:(lia) J). reflexivity.
Qed.
