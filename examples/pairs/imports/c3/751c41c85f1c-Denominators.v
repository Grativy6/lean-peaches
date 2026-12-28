(* Global direction, first step. A denominator bound from distinct small
   residues. The prime here is fixed at two. The coefficient loss depends
   on the number of sample points, never on the exponent of a word. *)
From Stdlib Require Import Arith ZArith List Lia.
Require Import LiftBits WordRows LocalSamples LiftRoots.
Require PolynomialRows SplitRows.
Import ListNotations.
Open Scope Z_scope.

Definition apart n (z:vec) :=
    forall i j,(i<n)%nat->(j<n)%nat->same 5 (z i) (z j)->i=j.

Lemma peel4 x y h w (pos:0<=h) (diff:~same 5 x y)
    (deep:(2^(h+4)|(x-y)*w)) : (2^h|w).
Proof.
  destruct (SplitRows.far 5 (x-y) diff) as [nz price].
  pose proof (SplitRows.strip (x-y) w (Z.to_nat h) (Z.to_nat (h+4)) nz ltac:(lia)) as ok.
  unfold PolynomialRows.bits in ok. rewrite !Z2Nat.id in ok by lia. exact (ok deep).
Qed.

Fixpoint fall (p:list Z) z : list Z :=
  match p with
  | []=>[]
  | _::s=>match s with []=>[] | _::_=> val s z::fall s z end
  end.

Lemma size p z : length (fall p z)=Nat.pred (length p).
Proof.
  induction p as [|a s ih];[reflexivity|]. destruct s as [|b s];[reflexivity|].
  change (S (length (fall (b::s) z))=S (length s)). now rewrite ih.
Qed.
Lemma at_point p z y : val (fall p z) y=slope p z y.
Proof.
  induction p as [|a s ih];[reflexivity|]. destruct s as [|b s].
  - change (0=0+y*0);ring.
  - change (val (b::s) z + y*val (fall (b::s) z) y=val (b::s) z+y*slope (b::s) z y).
    now rewrite ih.
Qed.

Lemma unpack p z t (d:(2^t|val p z)) (dv:forall x,In x (fall p z)->(2^t|x)) :
    forall x, In x p -> (2^t | x).
Proof.
  induction p as [|a s ih];[intros x []|].
  assert (v:(2^t|val s z)).
  { destruct s as [|b s].
    - apply Z.divide_0_r.
    - apply dv;now left. }
  intros x [<-|m].
  - change (2^t|a+z*val s z) in d.
    replace a with ((a+z*val s z)-z*val s z) by ring.
    apply Z.divide_sub_r;[exact d|apply Z.divide_mul_r,v].
  - apply ih;[assumption| |assumption]. intros y in0. apply dv.
    destruct s as [|b s];[contradiction|now right].
Qed.

Theorem all_coefficients n (z:vec) p t (pos:0<=t)
    (sep:apart n z) (degree:(length p<=n)%nat)
    (deep:forall i,(i<n)%nat->(2^(t+4*Z.of_nat n)|val p (z i))) :
    forall x,In x p -> (2^t | x).
Proof.
  revert p z sep degree deep. induction n as [|n ih];intros p z sep degree deep.
  - destruct p as [|a p];[intros x []|cbn in degree;lia].
  - set (h:=t+4*Z.of_nat n).
    assert (p0:(2^(h+4)|val p (z O))).
    { replace (h+4) with (t+4*Z.of_nat (S n)) by (unfold h;lia). apply deep;lia. }
    apply (unpack p (z O) t).
    + apply (below t (h+4));[unfold h;lia|exact p0].
    + apply (ih (fall p (z O)) (fun i=>z (S i))).
      * intros i j a b e. pose proof (sep (S i) (S j) ltac:(lia) ltac:(lia) e) as hj. lia.
      * rewrite size;lia.
      * intros i lt. rewrite at_point. apply (peel4 (z O) (z (S i)) h);[unfold h;lia| |].
        -- intro bad. pose proof (sep O (S i) ltac:(lia) ltac:(lia) bad). lia.
        -- rewrite <-difference. apply Z.divide_sub_r;[exact p0|].
           replace (h+4) with (t+4*Z.of_nat (S n)) by (unfold h;lia). apply deep;lia.
Qed.

Definition times (a:Z) (p:list Z) := map (Z.mul a) p.
Lemma at_times a p z : val (times a p) z=a*val p z.
Proof.
  induction p as [|b s ih];[change (0=a*0);ring|].
  change (a*b+z*val (times a s) z=a*(b+z*val s z)).
  rewrite ih;ring.
Qed.

Theorem denominators n (z:vec) p t (pos:0<=t)
    (sep:apart n z) (degree:(length p<=n)%nat)
    (deep:forall i,(i<n)%nat->(2^t|val p (z i))) :
    forall x,In x p -> (2^t | 2^(4*Z.of_nat n)*x).
Proof.
  set (c:=2^(4*Z.of_nat n)). intros x m.
  apply (all_coefficients n z (times c p) _ pos sep).
  - unfold times. rewrite length_map;exact degree.
  - intros i h. rewrite at_times,Z.pow_add_r by lia.
    destruct (deep i h) as [r e]. exists r. rewrite e. unfold c;ring.
  - apply in_map. exact m.
Qed.
