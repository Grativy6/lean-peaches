From Stdlib Require Import ZArith Lia.
Require Import OldLattice OldFence OldGridOrder.
Open Scope Z_scope.

Definition scale : Z := 2000000.
Definition Conflict (u v:Z) :=
    (u = 1688103492 /\ v = (-173230345)) \/
    (u = 1688120942 /\ v = (-173223200)) \/
    (u = 1688163849 /\ v = (-173205632)) \/
    (u = 1688170209 /\ v = (-173203028)) \/
    (u = 1688179031 /\ v = (-173199416)) \/
    (u = 1689405784 /\ v = (-172697444)) \/
    (u = 1690054737 /\ v = (-172432140)).

Definition SafeSides (i v:Z) :=
  838*scale <= i-1 /\ i+1 <= 852*scale /\
  value original (i-1) v scale < 0 /\ value rival (i-1) v scale < 0 /\
  0 < value original (i+1) v scale /\ 0 < value rival (i+1) v scale.

Theorem switch_law (u v:Z) (p:Conflict u v) :
    0 < value original u v scale /\ value rival u v scale < 0 /\
    1688076732 < u /\ u <= 1690286444 /\ -173241302 < v /\ v <= -172337454.
Proof.
  unfold Conflict in p. destruct p as [[a b]|[[a b]|[[a b]|[[a b]|[[a b]|[[a b]|[a b]]]]]]];
    subst; repeat split;vm_compute;discriminate || reflexivity.
Qed.

Theorem bypass (u i v:Z) (g:onGrid scale u v) (miss:u<>i) (s:SafeSides i v) :
    aligned scale u v.
Proof.
  destruct g as [l [h [a b]]]. destruct s as [l0 [h0 [e [f [w k]]]]].
  assert (pos:0<scale) by (unfold scale;lia).
  destruct (Z_lt_dec u i) as [p|p].
  - left. split.
    + eapply Z.le_lt_trans. 2:exact e. apply order_law;[left;reflexivity|..];lia.
    + eapply Z.le_lt_trans. 2:exact f. apply order_law;[right;reflexivity|..];lia.
  - right. split.
    + eapply Z.lt_le_trans. exact w. apply order_law;[left;reflexivity|..];lia.
    + eapply Z.lt_le_trans. exact k. apply order_law;[right;reflexivity|..];lia.
Qed.

Theorem aligned_law (u v:Z) (row:-173241304<=v /\ v<= -172337450)
    (scope:onGrid scale u v) (free:~Conflict u v) : aligned scale u v.
Proof.
  unfold scale in *.
  destruct (Z_le_dec v (-173230346)) as [b0|b0].
  { exact (tree_law 2000000 (-173241304) (-173230346) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range0 pass0_law). }
  destruct (Z.eq_dec v (-173230345)) as [e0|e0].
  { subst v. destruct (Z.eq_dec u 1688103492) as [q|q].
    - exfalso. apply free. unfold Conflict. lia.
    - apply (bypass u 1688103492 (-173230345) scope q). unfold SafeSides. repeat split;vm_compute;discriminate || reflexivity. }
  destruct (Z_le_dec v (-173223201)) as [b1|b1].
  { exact (tree_law 2000000 (-173230344) (-173223201) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range1 pass1_law). }
  destruct (Z.eq_dec v (-173223200)) as [e1|e1].
  { subst v. destruct (Z.eq_dec u 1688120942) as [q|q].
    - exfalso. apply free. unfold Conflict. lia.
    - apply (bypass u 1688120942 (-173223200) scope q). unfold SafeSides. repeat split;vm_compute;discriminate || reflexivity. }
  destruct (Z_le_dec v (-173205633)) as [b2|b2].
  { exact (tree_law 2000000 (-173223199) (-173205633) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range2 pass2_law). }
  destruct (Z.eq_dec v (-173205632)) as [e2|e2].
  { subst v. destruct (Z.eq_dec u 1688163849) as [q|q].
    - exfalso. apply free. unfold Conflict. lia.
    - apply (bypass u 1688163849 (-173205632) scope q). unfold SafeSides. repeat split;vm_compute;discriminate || reflexivity. }
  destruct (Z_le_dec v (-173203029)) as [b3|b3].
  { exact (tree_law 2000000 (-173205631) (-173203029) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range3 pass3_law). }
  destruct (Z.eq_dec v (-173203028)) as [e3|e3].
  { subst v. destruct (Z.eq_dec u 1688170209) as [q|q].
    - exfalso. apply free. unfold Conflict. lia.
    - apply (bypass u 1688170209 (-173203028) scope q). unfold SafeSides. repeat split;vm_compute;discriminate || reflexivity. }
  destruct (Z_le_dec v (-173199417)) as [b4|b4].
  { exact (tree_law 2000000 (-173203027) (-173199417) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range4 pass4_law). }
  destruct (Z.eq_dec v (-173199416)) as [e4|e4].
  { subst v. destruct (Z.eq_dec u 1688179031) as [q|q].
    - exfalso. apply free. unfold Conflict. lia.
    - apply (bypass u 1688179031 (-173199416) scope q). unfold SafeSides. repeat split;vm_compute;discriminate || reflexivity. }
  destruct (Z_le_dec v (-173102911)) as [b5|b5].
  { exact (tree_law 2000000 (-173199415) (-173102911) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range5 pass5_law). }
  destruct (Z_le_dec v (-172992307)) as [b6|b6].
  { exact (tree_law 2000000 (-173102910) (-172992307) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range6 pass6_law). }
  destruct (Z_le_dec v (-172892852)) as [b7|b7].
  { exact (tree_law 2000000 (-172992306) (-172892852) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range7 pass7_law). }
  destruct (Z_le_dec v (-172771186)) as [b8|b8].
  { exact (tree_law 2000000 (-172892851) (-172771186) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range8 pass8_law). }
  destruct (Z_le_dec v (-172697445)) as [b9|b9].
  { exact (tree_law 2000000 (-172771185) (-172697445) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range9 pass9_law). }
  destruct (Z.eq_dec v (-172697444)) as [e9|e9].
  { subst v. destruct (Z.eq_dec u 1689405784) as [q|q].
    - exfalso. apply free. unfold Conflict. lia.
    - apply (bypass u 1689405784 (-172697444) scope q). unfold SafeSides. repeat split;vm_compute;discriminate || reflexivity. }
  destruct (Z_le_dec v (-172593339)) as [b10|b10].
  { exact (tree_law 2000000 (-172697443) (-172593339) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range10 pass10_law). }
  destruct (Z_le_dec v (-172485668)) as [b11|b11].
  { exact (tree_law 2000000 (-172593338) (-172485668) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range11 pass11_law). }
  destruct (Z_le_dec v (-172432141)) as [b12|b12].
  { exact (tree_law 2000000 (-172485667) (-172432141) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range12 pass12_law). }
  destruct (Z.eq_dec v (-172432140)) as [e12|e12].
  { subst v. destruct (Z.eq_dec u 1690054737) as [q|q].
    - exfalso. apply free. unfold Conflict. lia.
    - apply (bypass u 1690054737 (-172432140) scope q). unfold SafeSides. repeat split;vm_compute;discriminate || reflexivity. }
  destruct (Z_le_dec v (-172337450)) as [b13|b13].
  { exact (tree_law 2000000 (-172432139) (-172337450) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range13 pass13_law). }
  lia.
Qed.

Theorem exact_law (u v:Z) (row:-173241304<=v /\ v<= -172337450) (g:onGrid scale u v) :
    aligned scale u v <-> ~Conflict u v.
Proof.
  split. intros h c. pose proof (switch_law u v c). unfold aligned in h. lia.
  exact (aligned_law u v row g).
Qed.
