From Stdlib Require Import ZArith Reals Lra Lia.
Require Import OldLattice OldFineGrid OldLens OldCommonCell OldSamePoint OldMotionArc OldGlide OldWalls OldOneMotion OldOrders.
Open Scope Z_scope.
Definition Drop (j:Z) := j=(1688103492) \/
  j=(1688120942) \/
  j=(-173205632) \/
  j=(-173203028) \/
  j=(-173199416) \/
  j=(1689405784) \/
  j=(-172432140).

Definition display (j:Z) : bool :=
  if Z.eqb j (1688103492) then false else
  if Z.eqb j (1688120942) then false else
  if Z.eqb j (-173205632) then false else
  if Z.eqb j (-173203028) then false else
  if Z.eqb j (-173199416) then false else
  if Z.eqb j (1689405784) then false else
  if Z.eqb j (-172432140) then false else true.

Theorem display_law (j:Z) : display j=true <-> ~Drop j.
Proof. unfold display,Drop. repeat case Z.eqb_spec;intuition (lia || discriminate). Qed.

Theorem safe_law : Clean display.
Proof.
  intros i j h. unfold Conflict in h. destruct h as [[a b]|[[a b]|[[a b]|[[a b]|[[a b]|[[a b]|[a b]]]]]]];
    subst;vm_compute;intuition discriminate.
Qed.

Theorem retain_law (n:nat) (bound:(n<=6)%nat) (i:Z) (odd:exists j:Z, i=2*j-1 \/ i=2*j+1) :
    display (i*10^Z.of_nat (6-n))=true.
Proof.
 rewrite display_law. destruct odd as [j h]. unfold Drop.
 destruct n as [|[|[|[|[|[|[|n]]]]]]];try lia;cbn [Nat.sub Z.of_nat Z.pow Pos.iter];lia.
Qed.

Open Scope R_scope.
Local Abbreviation K := R.
Theorem odd_law (x u:K) (same:Same display x u)
    (n:nat) (bound:(n<=6)%nat) (i:Z) (odd:exists j:Z,i=(2*j-1)%Z \/ i=(2*j+1)%Z) :
    (2*10^n*x<=IZR i <-> 2*10^n*u<=IZR i) /\ (IZR i<=2*10^n*x <-> IZR i<=2*10^n*u).
Proof.
  assert (h:0<2*10^n) by (apply Rmult_lt_0_compat;[lra|apply pow_lt;lra]).
  pose proof (threshold_law n bound i) as e.
  set (y:=wall (i*10^Z.of_nat (6-n))%Z) in *.
  destruct (same _ (or_introl (retain_law n bound i odd))) as [a b]. fold y in a,b.
  rewrite <-e. split;split;intro hx.
  - apply Rmult_le_compat_l;[lra|]. apply a. exact (Rmult_le_reg_l _ _ _ h hx).
  - apply Rmult_le_compat_l;[lra|]. apply a. exact (Rmult_le_reg_l _ _ _ h hx).
  - apply Rmult_le_compat_l;[lra|]. apply b. exact (Rmult_le_reg_l _ _ _ h hx).
  - apply Rmult_le_compat_l;[lra|]. apply b. exact (Rmult_le_reg_l _ _ _ h hx).
Qed.

Theorem reading_law (x u:K) (same:Same display x u) : SameReadings x u.
Proof.
  intros n bound i.
  pose proof (proj2 (odd_law x u same n bound (2*i-1)%Z (ex_intro _ i (or_introl eq_refl)))) as a.
  pose proof (proj1 (odd_law x u same n bound (2*i+1)%Z (ex_intro _ i (or_intror eq_refl)))) as b.
  rewrite minus_IZR,mult_IZR in a. rewrite plus_IZR,mult_IZR in b.
  unfold Read. rewrite a,b. reflexivity.
Qed.

Theorem earlier_ellipse_law :
    (0<disc original)%Z /\ det original<>0%Z /\ (disc rival<0)%Z /\ det rival<>0%Z /\
    exists f g:K->K, continuity f /\ continuity g /\ Rising 0 1 f /\ Rising 0 1 g /\
      forall t:K, 0<=t -> t<=1 -> eval rival (f t) (g t)=0 /\
        SameReadings (posX t) (f t) /\ SameReadings (posY t) (g t) /\
        Rabs (posX t-f t)<2/2000000 /\ Rabs (posY t-g t)<2/2000000.
Proof.
  destruct (trace_law safe_law) as [f [g [a [b [c [d match0]]]]]].
  destruct shapes_law as [p [q [r s]]]. split;[assumption|]. split;[assumption|].
  split;[assumption|]. split;[assumption|].
  exists f,g. split;[exact a|]. split;[exact b|]. split;[exact c|]. split;[exact d|].
  intros t l h. destruct (match0 t l h) as [on0 [x y]].
  exact (conj (proj2 on0) (conj (reading_law _ _ x) (conj (reading_law _ _ y)
    (conj (distance_law _ _ x) (distance_law _ _ y))))).
Qed.

Theorem full_fails : ~PerTime (fun _=>true).
Proof. intro h. exact (clean_law h 1688103492%Z (-173230345)%Z (or_introl (conj eq_refl eq_refl)) eq_refl eq_refl). Qed.
