(* Shift a coefficient list by p and double the step. Only the first
   three outputs are needed, but all input coefficients are accounted for. *)
From Stdlib Require Import Arith ZArith Lia Ring.
Require Import PolynomialRows SplitRows ForkModel CheckFork FixedCosts SlopeBudget.
Open Scope Z_scope.

Definition step p z (u:triple) :=
  let '(a,b,c):=u in (z+p*a,2*a+p*b,2*b+p*c).
Fixpoint move n p (f:coeffs) : triple :=
  match n with O=>(0,0,0) | S i=>step p (f O) (move i p (tail f)) end.

Lemma extra n p f : finite n f -> move (S n) p f=move n p f.
Proof.
  revert f. induction n;intros f F.
  - cbn [move step]. rewrite F by lia. repeat first [reflexivity|apply pair_equal_spec;split|ring].
  - change (step p (f O) (move (S n) p (tail f))=step p (f O) (move n p (tail f))).
    rewrite IHn;[easy|intros j J;apply F;lia].
Qed.
Lemma affine n p f g a b :
    move n p (fun j=>a*f j+b*g j)=merge (CheckFork.scale a (move n p f)) b (move n p g).
Proof.
  revert f g. induction n;intros f g.
  - cbn [move merge CheckFork.scale]. repeat first [reflexivity|apply pair_equal_spec;split|ring].
  - change (step p (a*f O+b*g O) (move n p (fun j=>a*tail f j+b*tail g j))=
           merge (CheckFork.scale a (step p (f O) (move n p (tail f)))) b (step p (g O) (move n p (tail g)))).
    rewrite IHn. destruct (move _ _ (tail f)) as [[x y] z],(move _ _ (tail g)) as [[r s] t].
    cbn [step CheckFork.scale merge]. repeat first [reflexivity|apply pair_equal_spec;split|ring].
Qed.
Lemma equal_move n p f g : (forall j,f j=g j) -> move n p f=move n p g.
Proof.
  revert f g. induction n;intros f g E;[easy|]. cbn [move]. rewrite E, (IHn (tail f) (tail g));[easy|intro j;apply E].
Qed.
Lemma add n p f g b : move n p (plus f b g)=merge (move n p f) b (move n p g).
Proof.
  transitivity (move n p (fun j=>1*f j+b*g j)).
  - apply equal_move. intro j. unfold plus. rewrite Z.mul_1_l. easy.
  - rewrite affine. destruct (move n p f) as [[x y] z]. cbn [CheckFork.scale]. now rewrite !Z.mul_1_l.

Qed.
Lemma line_move n p f a d : finite n f ->
   move (S n) p (line a d f)=draw (a+bits d*p) (bits (S d)) (move n p f).
Proof.
  intro F. unfold line. rewrite affine,(extra n p f F),twice.
  change (move (S n) p (prev f)) with (step p 0 (move n p f)).
  destruct (move n p f) as [[x y] z]. cbn [CheckFork.scale step merge draw].
  repeat first [reflexivity|apply pair_equal_spec;split|ring].
Qed.
Lemma base_move n p a d :
   move (S n) p (base a d n)=take (base (a+bits d*p) (S d) n).
Proof.
  induction n.
  - cbn [move base take first step]. unfold take,first. repeat first [reflexivity|apply pair_equal_spec;split|ring].
  - rewrite !showbase,line_move,IHn,drawer by exact (proj1 (base_ok _ _ _ 0)).
    replace (a-Z.of_nat n+bits d*p) with (a+bits d*p-Z.of_nat n) by ring. easy.
Qed.
Lemma piece_move k a d p n :
   move (S n) p (piece (Z.of_nat k) a d n)=take (piece (Z.of_nat k) (a+bits d*p) (S d) n).
Proof.
  induction n.
  - cbn [move piece take first step]. unfold take,first. repeat first [reflexivity|apply pair_equal_spec;split|ring].
  - cbn [piece]. rewrite add,line_move,IHn,base_move,join,drawer by exact (proj1 (piece_ok _ _ _ _ 0)).
    replace (a-Z.of_nat (S n)+bits d*p) with (a+bits d*p-Z.of_nat (S n)) by ring. easy.
Qed.


Lemma remainder n p f (M:Z) : (forall i,(M|f i)) ->
  exists u v w, move n p f=(M*u,2*M*v,4*M*w).
Proof.
  revert f. induction n;intros f F.
  - exists 0,0,0. cbn [move]. now rewrite !Z.mul_0_r.
  - destruct (F O) as [j J].
    destruct (IHn (tail f) (fun i=>F (S i))) as [x [y [z Z0]]].
    exists (j+p*x),(x+p*y),(y+p*z). cbn [move]. rewrite Z0,J.
    cbn [step]. repeat first [reflexivity|apply pair_equal_spec;split|ring].
Qed.

Definition child (y:Z) s p := y+bits s*p.
Lemma moved k y s p :
   move 138 p (local k y s) = take (local k (child y s p) (S s)).
Proof.
  unfold local. rewrite piece_move.
  replace (here y+bits (depthAt s)*p) with (here (child y s p)).
  - replace (depthAt (S s)) with (S (depthAt s)) by (unfold depthAt;lia). easy.
  - unfold here,child,depthAt. rewrite concat. change (bits 8) with 256. ring.
Qed.
Lemma shift_core n p f g M :
  move (S (S (S n))) p f=take g ->
  (forall i,(4*M|tail (tail (tail f)) i)) ->
  exists u v w,
    g O=f O+p*f 1%nat+p*p*f 2%nat+4*M*u /\
    g 1%nat=2*f 1%nat+4*p*f 2%nat+8*M*v /\
    g 2%nat=4*f 2%nat+16*M*w.
Proof.
  intros T P.
  destruct (remainder n p _ _ P) as [x [a [b E]]].
  change (step p (f O) (step p (f 1%nat) (step p (f 2%nat)
          (move n p (tail (tail (tail f))))))=take g) in T.
  rewrite E in T. unfold take in T. cbn [step] in T.
  apply pair_equal_spec in T as [T R]. apply pair_equal_spec in T as [C L].
  exists (p*p*p*x),(3*p*p*x+p*p*p*a),
    (3*p*x+3*p*p*a+p*p*p*b).
  rewrite <-C,<-L,<-R. split;[ring|]. split;ring.
Qed.

Lemma shift k y s p : (2<=s)%nat ->
  let f:=local k y s in let g:=local k (child y s p) (S s) in
  let M:=bits (orderAt s) in
  exists u v w,
    g O=f O+p*f 1%nat+p*p*f 2%nat+4*M*u /\
    g 1%nat=2*f 1%nat+4*p*f 2%nat+8*M*v /\
    g 2%nat=4*f 2%nat+16*M*w.
Proof.
  intros S0 f g M.
  assert (P:forall i,(4*M|tail (tail (tail f)) i)).
  { intro i. replace (4*M) with (bits (S (S (orderAt s)))) by
      (rewrite !twice; unfold M;ring).
    apply (lower _ (orderAt s+s)%nat);[lia|].
    apply (higher _ _ _ (S (S (S i))));lia. }
  exact (shift_core 135 p f g M (moved k y s p) P).
Qed.
