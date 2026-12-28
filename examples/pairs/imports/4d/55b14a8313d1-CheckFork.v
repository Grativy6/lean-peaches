(* Three coefficients suffice here. Every i-th coefficient contains
   2^(d*i), regardless of the allowance. *)
From Stdlib Require Import Arith ZArith Lia List Ring.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
   RawPrefix LowTape MixedTail ForkModel Minima ForkTail ScanWidth.
Open Scope Z_scope.
Import ListNotations.

Definition tilted d (f:coeffs) := forall j,(bits (d*j) | f j).
Lemma start_tilt d : tilted d first.
Proof.
  intros [|j];[rewrite Nat.mul_0_r;apply Z.divide_1_l|apply Z.divide_0_r].
Qed.
Lemma linear_tilt d f x : tilted d f -> tilted d (line x d f).
Proof.
  intros T j. unfold line. apply Z.divide_add_r;[apply Z.divide_mul_r,T|].
  destruct j;[rewrite Nat.mul_0_r;apply Z.divide_1_l|].
  rewrite Nat.mul_succ_r,Nat.add_comm,concat. apply Z.mul_divide_mono_l,T.
Qed.
Lemma tilt b a d n : tilted d (piece b a d n).
Proof.
  assert (B:forall i,tilted d (base a d i)).
  { induction i;[apply start_tilt|now apply linear_tilt]. }
  induction n;[apply start_tilt|].
  intro j. cbn [piece]. unfold plus. apply Z.divide_add_r.
  - now apply linear_tilt.
  - apply Z.divide_mul_r,B.
Qed.

Definition triple := (Z*Z*Z)%type.
Definition take (f:coeffs) : triple := (f O,f 1%nat,f 2%nat).
Definition draw x z (f:triple) : triple :=
  let '(u,v,w):=f in (x*u,x*v+z*u,x*w+z*v).
Definition merge (f:triple) x (g:triple) : triple :=
  let '(p,q,r):=f in let '(u,v,w):=g in (p+x*u,q+x*v,r+x*w).
Lemma drawer x d f : take (line x d f)=draw x (bits d) (take f).
Proof. unfold take,draw,line. cbn [prev]. rewrite Z.mul_0_r,Z.add_0_r. easy. Qed.
Lemma join f r g : take (plus f r g)=merge (take f) r (take g).
Proof. reflexivity. Qed.

(* Use the same two factorial scalings as Room B's LowTape. For a
   three-entry register each update is linear in its current entries. *)
Definition scale (a:Z) (t:triple) :=
  let '(x,y,z):=t in (a*x,a*y,a*z).
Fixpoint scan b a d n : triple*triple :=
  match n with
  | O=>((1,0,0),draw a (bits d) (1,0,0))
  | S i=>
     let '(f,g):=scan b a d i in
     let x:=a-Z.of_nat (S i) in
     let w:=(-2)*(b-Z.of_nat i) in
     (merge (scale (Z.of_nat (S i)) (draw x (bits d) f)) w g,
      scale w (draw x (bits d) g))
  end.
Lemma showbase a d i : base a d (S i)=line (a-Z.of_nat i) d (base a d i).
Proof. reflexivity. Qed.
Lemma scan_ok k a d n :
   scan (Z.of_nat k) a d n =
     (scale (fact n) (take (piece (Z.of_nat k) a d n)),
      scale (powerW k n) (take (base a d (S n)))).
Proof.
  induction n.
  - change (scan (Z.of_nat k) a d 0=(scale 1 (take first),scale (powerW k O)
     (take (line (a-0) d first)))).
    replace (powerW k O) with 1 by (unfold powerW,weight;rewrite FlatRoster.left;easy).
    rewrite drawer,Z.sub_0_r. cbn [scan scale draw take first]. repeat first [reflexivity | apply pair_equal_spec;split | ring].
  - cbn [scan]. rewrite IHn. cbn [piece]. rewrite (showbase a d (S n)). rewrite join,!drawer,stepW,W_ok.
    pose proof (stepW k n) as T. unfold powerW in T |- *. cbn [fact] in T |- *. 
    destruct (take (piece (Z.of_nat k) a d n)) as [[x y] z].
    destruct (take (base a d (S n))) as [[p q] r].
    cbn [scale merge draw].
    repeat first [reflexivity | apply pair_equal_spec;split | ring].
    all: match goal with |- _ = ?s * (?u + weight ?k (S ?n) * ?v) =>
      rewrite (Z.mul_add_distr_l s u), (Z.mul_assoc s (weight k (S n))), T end;ring.
Qed.

Definition test b a d n v (live:bool) :=
  let '(x,y,z):=fst (scan b a d n) in
  let h:=(v+rate n)%nat in
    (x mod bits h =? 0) &&
    ((if live then y else x) mod bits (S h) =? bits h) &&
    ((if live then z else y) mod bits (S h) =? 0) &&
    (z mod bits (S h) =? 0) &&
    Nat.leb (S v) (d*3).

Lemma odd_check y v : y mod bits (S v)=bits v ->
    (bits v|y) /\ ~(bits (S v)|y).
Proof.
  intro E. pose proof (Z.div_mod y _ (nonzero (S v))) as Q.
  split.
  - exists (2*(y/bits (S v))+1). rewrite E,twice in Q. rewrite twice. nia.
  - rewrite <-Z.mod_divide by apply nonzero. rewrite E. apply nonzero.
Qed.
Lemma cancel n v x : (bits (v+rate n)|fact n*x) <-> (bits v|x).
Proof.
  split.
  - apply strip;[apply nz_fac|unfold rate;lia].
  - intro T. rewrite Nat.add_comm,concat. apply times_dvd;[|exact T].
    destruct (extract _ (nz_fac n)) as [z Z0]. exists (2*z+1). unfold rate. rewrite Z0 at 1;ring.
Qed.
Lemma test_ok b a d n v live : test (Z.of_nat b) a d n v live=true ->
   tier v (if live then 1 else 0)%nat (piece (Z.of_nat b) a d n).
Proof.
  unfold test. rewrite scan_ok. unfold take. cbn [fst scale].
  rewrite !Bool.andb_true_iff,!Z.eqb_eq,Nat.leb_le.
  intros [[[[X Y] Z0] Z1] D].
  apply Z.mod_divide in X,Z0,Z1;try apply nonzero.
  apply odd_check in Y as [G V].
  assert (later:forall j,(3<=j)%nat -> (bits (S v)|piece (Z.of_nat b) a d n j)).
  { intros j L. exact (lower (S v) (d*j)%nat _ ltac:(nia) (tilt _ _ _ _ j)). }
  change (S (v+rate n)) with (S v+rate n)%nat in V,Z0,Z1.
  destruct live;rewrite cancel in G,V,Z0,Z1,X;split.
  - intros [|[|[|j]]];[exact X|exact G|exact (lower _ _ _ (Nat.le_succ_diag_r v) Z1)|apply (lower v (S v) _ (Nat.le_succ_diag_r v)),later;lia].
  - split;[exact V|]. intros [|[|[|j]]] I;try lia;auto;apply later;lia.
  - intros [|[|[|j]]];[exact X|exact (lower _ _ _ (Nat.le_succ_diag_r v) Z0)|exact (lower _ _ _ (Nat.le_succ_diag_r v) Z1)|apply (lower v (S v) _ (Nat.le_succ_diag_r v)),later;lia].
  - split;[exact V|]. intros [|[|[|j]]] I;try lia;auto;apply later;lia.
Qed.


(* All larger representatives of a class pass the identical coefficient test. *)
Fixpoint safe a d e q n :=
  match n with
  | O=>true
  | S i=> safe a d e q i &&
      Nat.leb (Nat.log2 (S i)) e &&
      Nat.leb (height (a-Z.of_nat (S i)) d+q) (e-Nat.log2 (S i)+S i)
  end.

Lemma change k b a d e q n :
  ending k b e -> safe a d e q n=true ->
  forall j,(bits (fee a d (S n)+q)|piece (Z.of_nat k) a d n j-piece (Z.of_nat b) a d n j).
Proof.
  intro H. induction n;intros T j.
  - cbn [piece]. rewrite Z.sub_diag;apply Z.divide_0_r.
  - cbn [safe] in T. rewrite !Bool.andb_true_iff,!Nat.leb_le in T.
    destruct T as [[R D] C0]. specialize (IHn R).
    set (x:=a-Z.of_nat (S n)). set (g:=height x d).
    set (f:=fun i=>piece (Z.of_nat k) a d n i-piece (Z.of_nat b) a d n i).
    assert (V:above (fee a d (S n)+q) f) by exact IHn.
    assert (L:(bits (fee a d (S (S n))+q) | line x d f j)).
    { change (bits (g+fee a d (S n)+q)|line x d f j).
      rewrite <-Nat.add_assoc. apply product_low;auto. }
    assert (U:(bits (g+q)| W (Z.of_nat k) (S n)-W (Z.of_nat b) (S n))).
    { rewrite !W_ok. apply (lower _ _ _ C0). rewrite concat.
      unfold weight. rewrite <-Z.mul_sub_distr_l.
      destruct (binary_cost _ _ _ _ D H) as [z Z0].
      exists (phase (S n)*z). rewrite Z0. ring. }
    assert (G:(bits (fee a d (S (S n))+q)|
       (W (Z.of_nat k) (S n)-W (Z.of_nat b) (S n))*base a d (S n) j)).
    { change (fee a d (S (S n))) with (g+fee a d (S n))%nat.
      replace (g+fee a d (S n)+q)%nat with ((g+q)+fee a d (S n))%nat by lia.
      rewrite concat. apply times_dvd;[exact U|apply near_base]. }
    refine (eq_ind _ (fun z=> (bits (fee a d (S (S n))+q)|z))
       (Z.divide_add_r _ _ _ L G) _ _).
    cbn [piece]. unfold line,plus,f,x. destruct j;cbn [prev];ring.
Qed.

Theorem certificate k b a d e q n v live :
  ending k b e -> (n<=b)%nat ->
  0<=a<bits d -> Z.of_nat n<a ->
  (v+d<=fee a d (S n)+n)%nat -> (S v<=fee a d (S n)+q)%nat ->
  safe a d e q n=true -> test (Z.of_nat b) a d n v live=true ->
  degree (full k a d) (samples k a d+(if live then 1 else 0))%nat.
Proof.
  intros E K A L H I C T.
  assert (K0:(n<=k)%nat) by (destruct E as [t ->];lia).
  apply (propagate k a d n v _ A L K0 H).
  - apply (transport _ _ _ _ (test_ok _ _ _ _ _ _ T)).
    intro j. apply (lower _ _ _ I). exact (change _ _ _ _ _ _ _ E C j).

Qed.
