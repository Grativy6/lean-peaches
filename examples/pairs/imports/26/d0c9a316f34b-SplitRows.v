(* A complete list can be two nodes short when the residual quadratic
   has no solution at the advertised precision. No polynomial library. *)
From Stdlib Require Import List ZArith Lia Sorting.Permutation.
Require Import PolynomialRows.
Import ListNotations.
Open Scope Z_scope.

Fixpoint trailing (p:BinNums.positive) : nat :=
  match p with xO k=>S (trailing k) | _=>O end.
Definition depth (x:Z) :=
  match x with Z0=>O | Zpos p | Zneg p=>trailing p end.

Lemma twice n : bits (S n)=2*bits n.
Proof. unfold bits. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma trailing_ok p : exists u, Z.pos p=bits (trailing p)*(2*u+1).
Proof.
  induction p as [p I|p I|].
  - exists (Z.pos p). rewrite Pos2Z.inj_xI. change (2*Z.pos p+1=1*(2*Z.pos p+1)). ring.
  - destruct I as [u H]. exists u. cbn [trailing].
    rewrite twice,Pos2Z.inj_xO,H. ring.
  - exists 0. reflexivity.
Qed.
Lemma extract x : x<>0 -> exists u, x=bits (depth x)*(2*u+1).
Proof.
  destruct x as [|p|p];intro X;[easy|apply trailing_ok|].
  destruct (trailing_ok p) as [u H]. exists (-u-1).
  change (-Z.pos p=bits (trailing p)*(2*(-u-1)+1)). rewrite H. ring.
Qed.
Lemma raise_bits lo hi : (lo<=hi)%nat -> (bits lo|bits hi).
Proof.
  intro E. replace hi with (lo+(hi-lo))%nat by lia. rewrite concat. apply Z.divide_factor_l.
Qed.
Lemma lower lo hi z : (lo<=hi)%nat -> (bits hi|z) -> (bits lo|z).
Proof. intros E. apply Z.divide_trans. now apply raise_bits. Qed.

Lemma discard d u y : (bits d | (2*u+1)*y) -> (bits d | y).
Proof.
  revert y. induction d;intros y [m M].
  - exists y. change (y=y*1). ring.
  - rewrite twice in M. set (z:=m*bits d-u*y).
    assert (Y:y=2*z) by (unfold z;nia).
    assert (D:(bits d|(2*u+1)*z)) by (exists m;nia).
    rewrite Y,twice. destruct (IHd z D) as [j ->]. exists j. ring.
Qed.
Lemma strip x y d e : x<>0 -> (d+depth x<=e)%nat ->
    (bits e | x*y) -> (bits d | y).
Proof.
  intros N E H. destruct (extract x N) as [u U].
  apply (discard d u). apply (lower (d+depth x)%nat e) in H;[|exact E].
  rewrite concat in H. destruct H as [m M]. rewrite U in M at 1. exists m.
  apply (proj1 (Z.mul_cancel_l _ _ (bits (depth x)) (nonzero _))).
  rewrite <-Z.mul_assoc in M. rewrite M. ring.
Qed.

Lemma far q x : ~(bits q | x) -> x<>0 /\ (depth x<q)%nat.
Proof.
  intro N. assert (X:x<>0) by (intro E;apply N;rewrite E;apply Z.divide_0_r).
  split;[exact X|]. destruct (le_lt_dec q (depth x)) as [L|L];[|exact L].
  exfalso. apply N. apply (lower _ _ x L).
  destruct (extract _ X) as [m M]. exists (2*m+1). rewrite M at 1. ring.
Qed.

Fixpoint cost (x:Z) (xs:list Z) :=
  match xs with []=>O | y::ys=>(depth (x-y)+cost x ys)%nat end.
Fixpoint finish (b c:Z) (xs:list Z) :=
  match xs with
  | []=>c
  | y::ys=>finish (b+y) (c+(b+y)*y) ys
  end.
Lemma perm_cost xs ys x : Permutation xs ys -> cost x xs=cost x ys.
Proof. intro P. induction P;cbn [cost];lia. Qed.
Lemma perm_finish xs ys (P:Permutation xs ys) :
    forall b c, finish b c xs=finish b c ys.
Proof.
  induction P;intros b c;cbn [finish];try reflexivity.
  - apply IHP.
  - replace (b+y+x) with (b+x+y) by ring.
    replace (c+(b+y)*y+(b+x+y)*x) with (c+(b+x)*x+(b+x+y)*y) by ring. reflexivity.
  - rewrite IHP1,IHP2. reflexivity.
Qed.

Lemma largest (w:Z->nat) (xs:list Z) : xs<>[] ->
   exists a ys, Permutation xs (a::ys) /\ forall y,In y ys -> (w y<=w a)%nat.
Proof.
  induction xs as [|h t I];intro;[easy|]. destruct t as [|x t].
  - exists h,[]. split;[apply Permutation_refl|easy].
  - destruct (I ltac:(discriminate)) as [a [ys [P E]]].
    destruct (le_dec (w h) (w a)).
    + exists a,(h::ys). split.
      * eapply Permutation_trans;[apply perm_skip;exact P|apply perm_swap].
      * intros y [<-|U];auto.
    + exists h,(a::ys). split;[apply perm_skip;exact P|].
      intros y [<-|U];[lia|specialize (E y U);lia].
Qed.

Definition remnant (two:bool) := if two then 2%nat else O.
Definition answer (two:bool) b c xs := if two then finish b c xs else 1.

(* Pay each lost factor of two only once. Removing a most expensive
   node guarantees that its value is divisible enough for all survivors. *)
Lemma interpolate (two:bool) h r :
  forall xs, length xs=S r -> NoDup xs ->
  forall b c f, grade (r+remnant two) 1 b c f ->
  (forall x, In x xs -> (bits (h+cost x xs) | f x)) ->
  (bits h | answer two b c xs).
Proof.
  induction r;intros xs L N b c f G E.
  - destruct xs as [|x [|y ys]];try discriminate.
    pose proof (lower h _ _ (Nat.le_add_r _ _) (E x (or_introl eq_refl))) as D.
    destruct two;cbn [answer finish].
    + rewrite (quadratic _ _ _ _ G) in D. now rewrite Z.mul_1_l in D.
    + now rewrite (G x) in D.
  - destruct (largest (fun x=>cost x xs) xs ltac:(intro T;subst;discriminate))
      as [a [ys [P A]]].
    pose proof (Permutation_length P) as J. cbn [length] in J.
    assert (V:NoDup (a::ys)) by (eapply Permutation_NoDup;eassumption).
    inversion V as [|? ? U W];subst.
    destruct (proj2 (proj2 G) a) as [g [K B]].
    rewrite Z.mul_1_l in K. unfold answer. rewrite (perm_finish _ _ P). cbn [finish].
    apply (IHr ys ltac:(lia) W (b+a) (c+(b+a)*a) g K).
    intros y Y. assert (T:y-a<>0) by (intro R;apply U;replace a with y by lia;exact Y).
    apply (strip _ _ _ (h+cost y xs)%nat T).
    + rewrite (perm_cost _ _ y P). cbn [cost]. lia.
    + rewrite <-B. apply Z.divide_sub_r.
      * apply E. eapply Permutation_in;[apply Permutation_sym;exact P|now right].
      * apply (lower _ (h+cost a xs)%nat);[specialize (A y Y);lia|].
        apply E. eapply Permutation_in;[apply Permutation_sym;exact P|now left].
Qed.

Fixpoint total (xs:list Z) :=
  match xs with []=>0 | x::ys=>x+total ys end.

Lemma expansion xs b c n : finish (b+n) (c+(b+n)*n) xs=
    finish b c xs+(b+total xs+n)*n.
Proof.
  revert b c. induction xs as [|x xs I];intros b c;cbn [total finish];[ring|].
  replace (c+(b+n)*n+(b+n+x)*x) with (c+(b+x)*x+(b+x+n)*n) by ring.
  replace (b+n+x) with (b+x+n) by ring. rewrite I. ring.
Qed.

(* Check the two possible obstructions here using at most three low bits
   after removing the forced factors of four. *)
Fixpoint impossible (r:nat) (d p:Z) :=
  match r with
  | O => (((p mod 4 =? 0) && (d mod 4 =? 3)) ||
          ((p mod 8 =? 0) && (d mod 8 =? 5)))%bool
  | S i => ((p mod 4 =? 0) && (d mod 4 =? 0) &&
        impossible i (d/4) (p/4))%bool
  end.

Lemma low_bits y : exists j, y*y=8*j \/ y*y=8*j+1 \/ y*y=8*j+4.
Proof.
  pose proof (Z.div_mod y 4 ltac:(lia)) as Y.
  pose proof (Z.mod_pos_bound y 4 ltac:(lia)).
  assert (E:y mod 4=0 \/ y mod 4=1 \/ y mod 4=2 \/ y mod 4=3) by lia.
  set (t:=y/4) in *. destruct E as [E|[E|[E|E]]];rewrite E in Y;rewrite Y.
  - exists (2*t*t). left;ring.
  - exists (2*t*t+t). right;left;ring.
  - exists (2*t*t+2*t). right;right;ring.
  - exists (2*t*t+3*t+1). right;left;ring.
Qed.

Lemma square_bad r d p : impossible r d p=true -> forall y j, y*y=d+j*p -> False.
Proof.
  revert d p. induction r;intros d p H y j Y;cbn [impossible] in H.
  - rewrite Bool.orb_true_iff,!Bool.andb_true_iff,!Z.eqb_eq in H.
    destruct (low_bits y) as [a A].
    destruct H as [[P D]|[P D]].
    + pose proof (Z.div_mod p 4 ltac:(lia)) as V. rewrite P,Z.add_0_r in V.
      pose proof (Z.div_mod d 4 ltac:(lia)) as U. rewrite D in U.
      rewrite V,U in Y. ring_simplify in Y. destruct A as [A|[A|A]];lia.
    + pose proof (Z.div_mod p 8 ltac:(lia)) as V. rewrite P,Z.add_0_r in V.
      pose proof (Z.div_mod d 8 ltac:(lia)) as U. rewrite D in U.
      rewrite V,U in Y. ring_simplify in Y. destruct A as [A|[A|A]];lia.
  - rewrite !Bool.andb_true_iff,!Z.eqb_eq in H. destruct H as [[P D] I].
    pose proof (Z.div_mod p 4 ltac:(lia)) as V. rewrite P,Z.add_0_r in V.
    pose proof (Z.div_mod d 4 ltac:(lia)) as U. rewrite D,Z.add_0_r in U.
    rewrite V,U in Y. ring_simplify in Y.
    pose proof (Z.div_mod y 2 ltac:(lia)) as M.
    pose proof (Z.mod_pos_bound y 2 ltac:(lia)).
    assert (E:y mod 2=0 \/ y mod 2=1) by lia.
    apply (IHr _ _ I (y/2) j).
    destruct E as [E|E];rewrite E in M;rewrite M in Y; ring_simplify in Y;lia.
Qed.

Definition obstruct (two:bool) r h b c xs :=
  if two then
    let a:=b+total xs in impossible r (a*a-4*finish b c xs) (4*bits h)
  else (0<?bits h-1).

Lemma obstruction two r h b c xs n : obstruct two r h b c xs=true ->
   (bits h|answer two (b+n) (c+(b+n)*n) xs) -> False.
Proof.
  destruct two;cbn [obstruct answer].
  - rewrite expansion. intros K [m M].
    apply (square_bad _ _ _ K (2*n+(b+total xs)) m).
    replace ((b+total xs)*(b+total xs)-4*finish b c xs + m*(4*bits h)) with
       ((b+total xs)*(b+total xs)+4*(m*bits h-finish b c xs)) by ring.
    rewrite <-M. ring.
  - rewrite Z.ltb_lt. intros E D. destruct (Z.divide_1_r _ D);lia.
Qed.

Theorem split_rows two r h q k d xs n :
  xs<>[] -> NoDup xs -> k=(length xs+remnant two)%nat ->
  obstruct two r h (leading k) (second k) xs=true ->
  (forall x, In x xs -> (bits d|poly k x)) ->
  (forall x, In x xs -> (h+cost x xs+q<=S d)%nat) ->
  (forall x, In x xs -> ~(bits q|x-n)) ->
  (bits d|poly k n) -> False.
Proof.
  intros L U E OX W C J A.
  assert (T:exists t, length xs=S t).
  { destruct xs;[contradiction|exists (length xs);reflexivity]. }
  destruct T as [t T]. rewrite T in E.
  pose proof (monic k) as G.
  replace k with (S (t+remnant two))%nat in G at 1 by lia.
  destruct (proj2 (proj2 G) n) as [g [Y D]]. rewrite Z.mul_1_l in Y.
  apply (obstruction _ _ _ _ _ _ n OX).
  apply (interpolate two h t _ T U _ _ _ Y).
  intros x X. destruct (far _ _ (J x X)) as [Nx Dx].
  apply (strip _ _ _ d Nx).
  - specialize (C x X). lia.
  - rewrite <-D. apply Z.divide_sub_r;auto.
Qed.
