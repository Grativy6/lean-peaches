(* The price of a prefix. The trailing-bit measurement and odd-factor
   cancellation adapt the integer lemmas in Room B's SplitRows.v (#008). *)
From Stdlib Require Import Arith ZArith Lia.
Require Import SeriesHead CenteredPairs SquareStep.
Open Scope Z_scope.

Fixpoint fac (r:nat) : Z := match r with O=>1 | S j=>Z.of_nat (S j)*fac j end.
Definition pow (r:nat) := 2^Z.of_nat r.
Fixpoint order (p:positive) : nat := match p with xO k=>S (order k) | _=>O end.
Definition depth (z:Z) := match z with Zpos p=>order p | _=>O end.
Definition part (r:nat) := pow (depth (fac r)).

Lemma pos r : 0<pow r.
Proof. unfold pow. apply Z.pow_pos_nonneg;lia. Qed.
Lemma twice r : pow (S r)=2*pow r.
Proof. unfold pow. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. easy. Qed.
Lemma split_pos p : exists u,Z.pos p=pow (order p)*(2*u+1).
Proof.
  induction p as [p I|p I|].
  - exists (Z.pos p). rewrite Pos2Z.inj_xI. change (2*Z.pos p+1=1*(2*Z.pos p+1));ring.
  - destruct I as [u H]. exists u. cbn [order]. rewrite twice,Pos2Z.inj_xO,H. ring.
  - exists 0. easy.
Qed.
Lemma odd_unit d u y : (pow d|(2*u+1)*y) -> (pow d|y).
Proof.
  revert y. induction d;intros y [r R].
  - exists y. change (y=y*1). ring.
  - rewrite twice in R. set (z:=r*pow d-u*y).
    assert (Y:y=2*z) by (unfold z;nia).
    assert (D:(pow d|(2*u+1)*z)) by (exists r;nia).
    rewrite Y,twice. destruct (IHd z D) as [t ->]. exists t. ring.
Qed.
Lemma factor r : exists u,fac r=part r*(2*u+1).
Proof.
  assert (F:0<fac r).
  { induction r;[easy|]. cbn [fac]. apply Z.mul_pos_pos;lia. }
  unfold part. destruct (fac r) as [|p|p];try lia. apply split_pos.
Qed.
Lemma inclusion i r : (i<=r)%nat -> (fac i|fac r).
Proof.
  intro L. induction L;[apply Z.divide_refl|]. cbn [fac]. apply Z.divide_mul_r;easy.
Qed.

(* No double factorial or rational square root is needed.
   Jump by two in the recurrence and use the full ordinary factorial. *)
Lemma jump n c f r : recurs r c f -> (S (S n)<=r)%nat ->
   fac (S (S n))*f (S (S n))=
     (Z.of_nat n+1)*(Z.of_nat n-1)*c*(fac n*f n).
Proof.
  intros [_ E] L. cbn [fac]. specialize (E _ L).
  replace (Z.of_nat (S (S n))*(Z.of_nat (S n)*fac n)*f (S (S n))) with
     (Z.of_nat (S n)*fac n*(Z.of_nat (S (S n))*f (S (S n)))) by ring.
  rewrite E,Nat2Z.inj_succ. ring.
Qed.
Lemma odd_jump r f : recurs r 1 f -> forall j,(j+j<=r)%nat ->
    exists u,fac (j+j)*f (j+j)%nat=(2*u+1)*f O.
Proof.
  intros T j. induction j;intro L.
  - exists 0. change (1*f O=(2*0+1)*f O). ring.
  - replace (S j+S j)%nat with (S (S (j+j))) by lia.
    destruct (IHj ltac:(lia)) as [u U].
    rewrite (jump (j+j)%nat _ _ _ T ltac:(lia)),U,Nat2Z.inj_add.
    exists (4*Z.of_nat j*Z.of_nat j*u+2*Z.of_nat j*Z.of_nat j-u-1). ring.
Qed.
Lemma covered r f : recurs r 4 f -> forall j,(j<=r)%nat ->
    (pow j|fac j*f j).
Proof.
  intros T j. induction j using lt_wf_ind. intro L. destruct j as [|[|j]].
  - exists (fac O*f O). change (fac O*f O=fac O*f O*1). ring.
  - rewrite (proj1 T L),Z.mul_0_r. apply Z.divide_0_r.
  - destruct (H j ltac:(lia) ltac:(lia)) as [u U].
    rewrite (jump j _ _ _ T L),U,!twice.
    exists ((Z.of_nat j+1)*(Z.of_nat j-1)*u). ring.
Qed.

Lemma must_pay r s : 0<s -> accepts (block 1) r s -> (part r|s).
Proof.
  intros P [f H]. pose proof (proj1 H) as F.
  pose proof (proj1 (equation 1 f r s ltac:(lia) F) H) as E.
  destruct (factor r) as [u U].
  pose proof (Nat.div_mod r 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound r 2 ltac:(lia)).
  set (j:=(r/2)%nat) in *. destruct (odd_jump r f E j ltac:(lia)) as [v V].
  rewrite F in V. destruct (Nat.eq_dec r (j+j)) as [A|A].
  - apply (odd_unit _ v). rewrite <-V,<- A. fold (part r). rewrite U. exists ((2*u+1)*f r);ring.
  - assert (B:r=S (j+j)) by lia.
    assert (J:Z.of_nat r=2*Z.of_nat j+1) by lia.
    apply (odd_unit _ v). apply (odd_unit _ (Z.of_nat j)).
    rewrite <-V,<-J,Z.mul_assoc.
    replace (Z.of_nat r*fac (j+j)) with (fac r) by (rewrite B;easy).
    fold (part r). rewrite U. exists ((2*u+1)*f (j+j)%nat);ring.
Qed.
Lemma pays_each r s f : (part r|s) -> recurs r 4 f ->
   forall j,(j<=r)%nat -> (pow j | s*f j).
Proof.
  intros [b B] H j L. destruct (factor r) as [u U].
  destruct (inclusion _ _ L) as [v V].
  destruct (covered _ _ H _ L) as [w W].
  apply (odd_unit _ u). exists (b*v*w).
  replace ((2*u+1)*(s*f j)) with (b*fac r*f j) by (rewrite U,B;ring).
  rewrite V. replace (b*(v*fac j)*f j) with (b*v*(fac j*f j)) by ring. rewrite W;ring.
Qed.
Lemma enough r s : 0<s -> (part r|s) -> accepts (block 1) r s.
Proof.
  intros P S0. destruct (doubled r) as [f H]. pose proof (proj1 H) as F.
  pose proof (proj1 (equation 4 f r 1 ltac:(lia) F) H) as E.
  set (a:=fun j=>s*f j/pow j).
  assert (L:forall j,(j<=r)%nat -> pow j*a j=s*f j).
  { intros j J. unfold a. symmetry. apply (proj2 (Z.div_exact _ (pow j) ltac:(pose proof (pos j);lia))).
    apply Z.mod_divide;[pose proof (pos j);lia|]. exact (pays_each _ _ _ S0 E _ J). }
  assert (Y:a O=s).
  { specialize (L O ltac:(lia)). change (1*a O=s*f O) in L. rewrite F in L;lia. }
  exists a. apply (proj2 (equation 1 a r s ltac:(lia) Y)).
  split.
  - intro T. specialize (L _ T). rewrite (proj1 E T) in L.
    change (2*a 1%nat=s*0) in L. lia.
  - intros i I. apply (proj1 (Z.mul_cancel_l _ _ (pow (S (S i))) ltac:(pose proof (pos (S (S i)));lia))).
    replace (pow (S (S i))*(Z.of_nat (S (S i))*a (S (S i)))) with
      (Z.of_nat (S (S i))*(pow (S (S i))*a (S (S i)))) by ring.
    rewrite L by lia. rewrite !twice.
    replace (2*(2*pow i)*(1*(Z.of_nat i-1)*a i)) with
      (4*(Z.of_nat i-1)*(pow i*a i)) by ring.
    rewrite L by lia. pose proof (proj2 E _ I) as J.
    replace (Z.of_nat (S (S i))*(s*f (S (S i)))) with
       (s*(Z.of_nat (S (S i))*f (S (S i)))) by ring. rewrite J. ring.
Qed.

Definition cost (m r:nat) :=
  if Nat.eqb (m mod 2) 0 then 1%nat else (2^depth (fac r))%nat.

Lemma cast a b : (Z.of_nat a | Z.of_nat b) <-> Nat.divide a b.
Proof.
  split.
  - intros [u E]. destruct (Nat.eq_dec a 0) as [->|X].
    + exists O;lia.
    + assert (0<=u) by nia. apply (f_equal Z.to_nat) in E.
      rewrite Z2Nat.inj_mul,!Nat2Z.id in E by lia. now exists (Z.to_nat u).
  - intros [u ->]. rewrite Nat2Z.inj_mul. now exists (Z.of_nat u).
Qed.
Theorem any_prefix m r s : (0<s)%nat ->
  (accepts (coeff m) r (Z.of_nat s) <-> Nat.divide (cost m r) s).
Proof.
  intro P. unfold cost. pose proof (Nat.div_mod m 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
  destruct (Nat.eqb (m mod 2) 0) eqn:A.
  - apply Nat.eqb_eq in A. split;[apply (fun _=>Nat.divide_1_l s)|].
    replace m with (m/2+m/2)%nat by lia. intro;apply even_case.
  - apply Nat.eqb_neq in A. replace m with (S (m/2+m/2)) by lia.
    rewrite odd_case,<-cast,Nat2Z.inj_pow.
    change (accepts (block 1) r (Z.of_nat s) <-> (part r|Z.of_nat s)).
    split;[apply must_pay|apply enough];lia.
Qed.

Definition matches (p:seq) (r s:nat) := accepts p r (Z.of_nat s).
Lemma congruent r s p q : p O=1 -> q O=1 ->
   (forall i,(i<=r)%nat->(4|p i-q i)) ->
   (matches p r s <-> matches q r s).
Proof.
  intros A B H. unfold matches.
  set (v:=fun i=>if Nat.leb i r then q i else p i).
  assert (E:prefix r v q).
  { intros i I. unfold v. now rewrite (proj2 (Nat.leb_le _ _) I). }
  assert (V:v O=1) by (rewrite E by lia;easy).
  assert (K:same4 p v).
  { intro i. unfold v. destruct (Nat.leb i r) eqn:D.
    - apply Nat.leb_le in D. now apply H.
    - rewrite Z.sub_diag. apply Z.divide_0_r. }
  rewrite (four_rule p v r _ A V K).
  split;intros [f [F U]];exists f;split;try assumption.
  - intros i I. rewrite <-E by easy. now apply U.
  - intros i I. rewrite E by easy. now apply U.
Qed.
Definition bad (i:nat) := match i with O=>1 | S O=>2 | _=>0 end.
Lemma small_failure : ~matches bad 2 1.
Proof.
  intros [f [F H]]. pose proof (H 1%nat ltac:(lia)) as A. pose proof (H 2%nat ltac:(lia)) as B.
  change (f O=1) in F.
  change (f O*f 1%nat+f 1%nat*f O=2) in A.
  change (f O*f 2%nat+(f 1%nat*f 1%nat+f 2%nat*f O)=0) in B.
  rewrite F in A,B. assert (f 1%nat=1) by lia. rewrite H0 in B. lia.
Qed.
Lemma small_fit : matches bad 2 2.
Proof.
  exists (fun i=>match i with O | S O=>2 | _=> -1 end).
  split;[easy|]. intros [|[|[|i]]] I;[easy|easy|easy|lia].
Qed.
