(* Only the omitted second pole can change the lowest digit.
   Higher input digits never affect the decision at that level. *)
From Stdlib Require Import Arith ZArith Lia Ring.
Require Import PolynomialRows SplitRows Segment RawPrefix ScaledRows
   ForkModel ScanWidth FixedCosts SlopeBudget.
Require RowScale.
Open Scope Z_scope.

Definition pulse v i z := exists u:Z, z=bits v*(i+2*u).

Lemma pulse_sum v i x y :
  pulse v i x -> (bits (S v)|y) -> pulse v i (x+y).
Proof.
  intros [u U] [w W]. exists (u+w). rewrite twice in W. rewrite U,W;ring.
Qed.
Lemma pulse_factor p h i x y :
  pulse p i x -> (exists t, y=bits h*(1+2*t)) -> pulse (h+p) i (y*x).
Proof.
  intros [u U] [w W]. exists (u+w*(i+2*u)). rewrite concat,U,W. ring.
Qed.

Lemma weights k :
    W (Z.of_nat k) 1= -2*Z.of_nat k /\
    W (Z.of_nat k) 2= 2*Z.of_nat k*(Z.of_nat k-1).
Proof.
  rewrite !W_ok. unfold weight. rewrite RowScale.one_count. split;[reflexivity|].
  pose proof (f_equal Z.of_nat (RowScale.two_count k)) as H.
  rewrite Nat2Z.inj_add,!Nat2Z.inj_mul in H.
  change (4*Z.of_nat (RowScale.F.bin k 2)=2*Z.of_nat k*(Z.of_nat k-1)).
  change (Z.of_nat 2) with 2 in H. nia.
Qed.
Lemma second k y s :
  piece (Z.of_nat k) (here y) (depthAt s) 2 O=
  (here y-2)*(here y-1-2*Z.of_nat k*here y) +
   2*Z.of_nat k*(Z.of_nat k-1)*(here y-1)*here y.
Proof.
  destruct (weights k) as [U V].
  cbn [piece base]. unfold ForkModel.plus,ForkModel.line. cbn [prev first].
  rewrite U,V. replace (Z.of_nat 1) with 1 by reflexivity.
  replace (Z.of_nat 2) with 2 by reflexivity. replace (Z.of_nat 0) with 0 by reflexivity. ring.
Qed.
Lemma start b i e y s : (7<=e)%nat ->
  let k:=(b+i*2^e)%nat in
  pulse (total 3+(e-2)) (Z.of_nat i)
      (piece (Z.of_nat k) (here y) (depthAt s) 2 O-
       piece (Z.of_nat b) (here y) (depthAt s) 2 O).
Proof.
  intros E k. set (z:=here y).
  assert (K:Z.of_nat k=Z.of_nat b+Z.of_nat i*bits e).
  { unfold k,bits. rewrite Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow. reflexivity. }
  assert (D:exists v,Z.of_nat k+Z.of_nat b=2*v).
  { destruct (raise_bits 1 e ltac:(lia)) as [u U].
    change (bits 1) with 2 in U. exists (Z.of_nat b+Z.of_nat i*u). rewrite K,U;ring. }
  destruct D as [v V].
  assert (L:exists w,(Z.of_nat k+Z.of_nat b-1)*(z-1)-(z-2)=1+2*w).
  { exists (v*(z-1)-z+1).
    rewrite V. ring. }
  destruct L as [w W0].
  unfold z. rewrite !second. fold z.
  replace (total 3+(e-2))%nat with (2+e)%nat by (pose proof (proj2 (proj2 facts));lia).
  unfold pulse. rewrite concat. change (bits 2) with 4.
  replace ((z-2)*(z-1-2*Z.of_nat k*z)+2*Z.of_nat k*(Z.of_nat k-1)*(z-1)*z-
    ((z-2)*(z-1-2*Z.of_nat b*z)+2*Z.of_nat b*(Z.of_nat b-1)*(z-1)*z)) with
    (2*z*(Z.of_nat k-Z.of_nat b)*((Z.of_nat k+Z.of_nat b-1)*(z-1)-(z-2))) by ring.
  rewrite W0,K. exists (Z.of_nat i*(34+64*y+(69+128*y)*w)). unfold z,here. ring.
Qed.


Lemma fixed j y s : (j<138)%nat ->
    (bits (total j)|base (here y) (depthAt s) j O).
Proof.
  intro J. pose proof (proj1 (bases y s j ltac:(lia)) O) as D.
  rewrite Nat.mul_0_l,Nat.add_0_r in D. exact D.
Qed.

Lemma pulse_until n b i e y s : (7<=e)%nat -> (2<=n<138)%nat ->
  let k:=(b+i*2^e)%nat in
  pulse (total (S n)+(e-2)) (Z.of_nat i)
      (piece (Z.of_nat k) (here y) (depthAt s) n O-
       piece (Z.of_nat b) (here y) (depthAt s) n O).
Proof.
  intros E [L N]. induction L as [|n L I].
  - exact (start _ _ _ _ _ E).
  - set (k:=(b+i*2^e)%nat) in *.
    set (a:=here y). set (j:=S n) in *.
    assert (W1:(bits (cost j+S (e-2))|W (Z.of_nat k) j-W (Z.of_nat b) j)).
    { destruct (small j ltac:(unfold j;lia)) as [_ [U [_ V]]].
      specialize (V ltac:(unfold j;lia)).
      apply (lower _ (j+(e-Nat.log2 j))%nat);[lia|].
      rewrite !W_ok,concat. unfold weight. rewrite <-Z.mul_sub_distr_l.
      apply times_dvd;[apply Z.divide_factor_r|]. apply binary_cost;[lia|exists i;easy]. }
    specialize (I ltac:(unfold j in *;lia)).
    set (v:=(total j+(e-2))%nat).
    set (f:=fun w=>piece (Z.of_nat w) a (depthAt s) n O).
    set (g:=base a (depthAt s) j O).
    assert (Y:pulse (cost j+v) (Z.of_nat i)
          ((a-Z.of_nat j)*(f k-f b))) by (apply pulse_factor;[exact I|apply exact_cost;auto]).
    assert (G:(bits (S (cost j+v)) | (W (Z.of_nat k) j-W (Z.of_nat b) j)*g)).
    { replace (S (cost j+v)) with (cost j+S (e-2)+total j)%nat by (unfold v;lia).
      rewrite concat. apply times_dvd;[auto|apply fixed;auto]. }
    replace (total (S j)+(e-2))%nat with (cost j+v)%nat by
      (change (total (S j)) with (cost j+total j)%nat;unfold v;lia).
    apply (eq_ind _ (fun z=>pulse (cost j+v) (Z.of_nat i) z) (pulse_sum _ _ _ _ Y G)).
    unfold g,j,f,a. cbn [piece]. unfold ForkModel.line,ForkModel.plus;cbn [prev];ring.
Qed.

Definition extension b e i := (b+i*2^e)%nat.
Theorem toggle b i s y e : (7<=e)%nat ->
   pulse (133+e) (Z.of_nat i) (local (extension b e i) y s O-local b y s O).
Proof.
  intro E. pose proof (pulse_until 137 b i e y s E ltac:(lia)) as T.
  rewrite (proj1 facts) in T. replace (135+(e-2))%nat with (133+e)%nat in T by lia.
  exact T.
Qed.
Theorem rest b i s y e j : (7<=e)%nat ->
  (bits (133+e+j*(s+1)) | local (extension b e i) y s j-local b y s j).
Proof.
  intro E. pose proof (alters (extension b e i) b y s 137 e ltac:(lia) E
     (ex_intro _ i eq_refl) j) as T.
  rewrite (proj1 facts) in T. replace (135+(e-2))%nat with (133+e)%nat in T by lia.
  exact T.
Qed.
