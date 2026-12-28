From Stdlib Require Import ZArith Reals Lra Lia.
Require Import TenGuard TenReports BorrowedDigit ClockData.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation inject := IZR.
Definition value (p : Poly) (h : K) :=
  inject (pc p) + inject (pl p)*h + inject (ps p)*h*h.

Definition original (p : Poly) (t : K) :=
  inject (pc p)*inject unitTime*inject unitTime + inject (pl p)*inject unitTime*t + inject (ps p)*t*t.

Definition budget (d : K) :=
  inject offset - inject rate*d - inject bow*d*d.

Theorem shift_law (p : Poly) (i : Zed) (h : K) :
    value (curve p i) h = original p (inject (nominal i) + h).
Proof.
  unfold value,curve,shiftBy,original. cbn [pc pl ps poly fst snd].
  repeat first [rewrite plus_IZR|rewrite mult_IZR]. ring.
Qed.

Theorem combine_law (p q : Poly) (a b : Zed) (h : K) :
    value (combine p q a b) h = inject a * value p h + inject b * value q h.
Proof.
  unfold value,combine. cbn [pc pl ps poly fst snd].
  repeat first [rewrite plus_IZR|rewrite mult_IZR]. ring.
Qed.

Theorem cast_positive (v : Zed) (h : (0<v)%Z) : 0<inject v.
Proof. apply IZR_lt. exact h. Qed.

Theorem positive_law (a b c m x : K) (hm : 0<m) (l : -m<=x) (r : x<=m)
    (first : 0<a-b*m+c*m*m) (middle : 0<a-c*m*m) (last : 0<a+b*m+c*m*m) :
    0<a+b*x+c*x*x.
Proof.
  assert (eq:(m+m)*(m+m)*(a+b*x+c*x*x) =
      (m-x)*(m-x)*(a-b*m+c*m*m) + (m+x)*(m+x)*(a+b*m+c*m*m) +
      ((m-x)*(m+x)+(m-x)*(m+x))*(a-c*m*m)) by ring.
  apply (Rmult_lt_reg_l ((m+m)*(m+m)));[nra|].
  rewrite eq,Rmult_0_r.
  assert (s:0<=((m-x)*(m+x)+(m-x)*(m+x))*(a-c*m*m)) by (apply Rmult_le_pos;nra).
  assert (u:0<=(m-x)*(m-x)*(a-b*m+c*m*m)) by (apply Rmult_le_pos;nra).
  assert (v:0<=(m+x)*(m+x)*(a+b*m+c*m*m)) by (apply Rmult_le_pos;nra).
  destruct (Req_dec m x).
  - assert (0<(m+x)*(m+x)*(a+b*m+c*m*m)) by (apply Rmult_lt_0_compat;nra). lra.
  - assert (0<(m-x)*(m-x)*(a-b*m+c*m*m)) by (apply Rmult_lt_0_compat;nra). lra.
Qed.

Theorem interval_law (p : Poly) (h : K) (cert : secure p)
    (lo : -(inject windowSize)<=h) (hi : h<=inject windowSize) : 0<value p h.
Proof.
  destruct cert as [l [m r]].
  pose proof (cast_positive _ l) as l0. pose proof (cast_positive _ m) as m0.
  pose proof (cast_positive _ r) as r0.
  apply (positive_law _ _ _ _ _ (cast_positive windowSize (ltac:(reflexivity))) lo hi).
  all: unfold atI in l0,r0;
    repeat first [rewrite plus_IZR in *|rewrite mult_IZR in *|rewrite minus_IZR in *];lra.
Qed.

Theorem boundary_law (d : K) : value critical (-d) = budget d.
Proof.
  destruct edge_law as [a [b [c _]]]. unfold eqI in a,b,c.
  unfold value,budget. rewrite a,b,c,minus_IZR. change (IZR 0) with 0. ring.
Qed.

Theorem decreasing_law (d e : K) (hd : -(inject windowSize)<=d) (he : d <= e) :
    budget e <= budget d.
Proof.
  assert (b:0<inject bow) by (apply cast_positive;reflexivity).
  assert (a:0<inject rate - (inject bow * inject windowSize + inject bow * inject windowSize)).
  { rewrite <-mult_IZR,<-plus_IZR,<-minus_IZR. apply cast_positive. vm_compute. reflexivity. }
  assert (u:0<=inject rate + inject bow*d + inject bow*e) by nra.
  assert (heq:budget d-budget e=(e-d)*(inject rate+inject bow*d+inject bow*e))
    by (unfold budget;ring).
  assert (v:0<=(e-d)*(inject rate+inject bow*d+inject bow*e)) by (apply Rmult_le_pos;lra).
  lra.
Qed.

Theorem at_law (p : Poly) (i : Zed) :
    value p (inject i) = inject (atI p i).
Proof. unfold value,atI. repeat first [rewrite plus_IZR|rewrite mult_IZR]. reflexivity. Qed.

Theorem bracket_law :
    0 < budget (inject 18) /\ budget (inject windowSize) < 0.
Proof.
  destruct (proj2 (proj2 (proj2 (proj2 edge_law)))) as [a b].
  rewrite <-!boundary_law,<-!opp_IZR,!at_law. split; apply IZR_lt;assumption.
Qed.

Theorem small_law (d:K) (h:0<budget d) : d<inject windowSize.
Proof.
  destruct (Rlt_dec d (inject windowSize)) as [k|k]. exact k.
  pose proof (cast_positive windowSize (ltac:(reflexivity))).
  pose proof (decreasing_law (inject windowSize) d (ltac:(lra)) (ltac:(lra))).
  pose proof (proj2 bracket_law). lra.
Qed.

Theorem worst_law (d h:K) (ok:0<budget d) (mh:-d<=h) (ph:h<=d) :
    0<value critical h.
Proof.
  pose proof (small_law d ok).
  pose proof (decreasing_law (-h) d (ltac:(lra)) (ltac:(lra))) as he.
  rewrite <- (boundary_law (-h)),Ropp_involutive in he. lra.
Qed.

Theorem cut_law (d:K) (hd:0<=d) (h:budget d<=0) :
    exists v:K, 0<=v /\ v<=d /\ v<=inject windowSize /\ budget v<=0.
Proof.
  destruct (Rle_dec d (inject windowSize)).
  - exists d. repeat split;lra.
  - pose proof (proj2 bracket_law).
    pose proof (cast_positive windowSize (ltac:(reflexivity))).
    exists (inject windowSize). repeat split;lra.
Qed.

Theorem offset_law (p:Poly) (i x y:Zed) (h:K) :
    value (lowGap p i x) h + value (highGap p i y) h =
      inject (2*(y+1-x)) * value (curve coordD i) h.
Proof.
  unfold lowGap,highGap. rewrite !combine_law.
  repeat first [rewrite plus_IZR|rewrite mult_IZR|rewrite minus_IZR]. ring.
Qed.

Definition ReportsAt (p:Poly) (i z:Zed) (h:K) :=
  0<=value (lowGap p i z) h /\ 0<=value (highGap p i z) h.

Theorem unique_law (p:Poly) (i x y:Zed) (h:K)
    (den:0<value (curve coordD i) h)
    (lo:0<value (lowGap p i x) h) (hi:0<value (highGap p i x) h) :
    ReportsAt p i y h <-> y=x.
Proof.
  split.
  - intros [a b].
    assert (force:forall u v:Z,0<value (lowGap p i u) h+value (highGap p i v) h -> (u<=v)%Z).
    { intros u v pos. rewrite offset_law in pos.
      destruct (Z_le_dec u v) as [le|gt]. exact le.
      assert (inj: inject (2*(v+1-u))<=0) by (apply IZR_le;lia). nra. }
    apply Z.le_antisymm;apply force;lra.
  - intros ->. split;lra.
Qed.
