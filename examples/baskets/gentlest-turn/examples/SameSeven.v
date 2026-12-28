From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn.

Definition Fixed (d:nat) (c a b:Spot) := Trace 1 d c a b (inMask seven).
Definition Angle (c a b:Spot) :=
    (0 < Product c a b /\ 207259 * mag (Area c a b) <= 104720 * Product c a b)%Z.
Definition mid : Spot := (369%Z,199%Z).
Definition rightmost : Spot := (569%Z,34%Z).

Theorem original_group (d:nat) (c a b:Spot) (h:Fixed d c a b) : Seven d c a b.
Proof. exists (inMask seven). split. exact h. unfold below,sevenN. rewrite round_count. reflexivity. Qed.

Lemma excludes (d:nat) (c a b:Spot) (role:Role d c a b)
    (p:Spot) (hr:In p report) (ne:~In p quartet) : ~ Reach d c a p.
Proof.
  pose (f:= StripOf 1 d (Ydiff c a) (negZ (Xdiff c a)) c).
  destruct role as [pos [ha [_ [q _]]]].
  assert (line:OneLine 1 f) by exact (arm_law 1 d c a pos ha).
  assert (fits:forall z, Reach d c a z -> yes (f z)).
  { intros z [r [cell seg]]. exact (box_law 1 d _ _ c z r cell (proj1 seg)). }
  assert (sub:Inside report (inMask quartet) f).
  { intros z _ h. apply fits. apply q. exact (in_points _ _ h). }
  pose proof (inclusion_law _ _ _ sub) as le. unfold below in le. rewrite marked in le.
  intro r. destruct (scarce f line) as [low|inside].
  - exact (Nat.lt_irrefl 3 (Nat.le_trans _ _ _ le low)).
  - exact (ne (in_points _ _ (inside p hr (fits p r)))).
Qed.

Lemma other (d:nat) (c a b:Spot) (role:Role d c a b) (h:Fixed d c a b)
    (p:Spot) (hr:In p report) (hp:In p seven) (ne:~In p quartet) : Reach d c b p.
Proof.
  assert (e:yes (inMask seven p)) by (unfold inMask,yes; destruct (in_dec spotEq p seven);auto;contradiction).
  destruct (proj2 (proj2 (proj2 h)) p e) as [z [cell [bad|good]]].
  - exfalso. apply (excludes d c a b role p hr ne). exists z. now split.
  - exists z. now split.
Qed.

Lemma q_bounds (d:nat) (c a b:Spot) (role:Role d c a b) :
    let x:=Xdiff c a in let y:=Ydiff c a in
    ((0<x -> -149*x <= 640*y /\ 873*y <= -202*x) /\
    (x<0 -> -149*(-x) <= 640*(-y) /\ 873*(-y) <= -202*(-x)))%Z.
Proof.
  destruct role as [pos [_ [_ [q _]]]].
  pose proof (q west (or_introl eq_refl)) as w.
  pose proof (q east (or_intror (or_intror (or_intror (or_introl eq_refl))))) as e.
  pose proof (q northQ (or_intror (or_intror (or_introl eq_refl)))) as n.
  pose proof (q ((-249)%Z,168%Z) (or_intror (or_introl eq_refl))) as l.
  pose proof (along _ _ _ _ _ pos w n) as wn. pose proof (along _ _ _ _ _ pos n w) as nw.
  pose proof (along _ _ _ _ _ pos e l) as ew. pose proof (along _ _ _ _ _ pos l e) as we.
  unfold LowerEdge,leZ,Dot,Norm,addZ,mulZ,mag,castZ,xx,yy,west,east,northQ in wn,nw,ew,we.
  cbn [fst snd] in wn,nw,ew,we. lia.
Qed.

Lemma t_bounds (d:nat) (c a b:Spot) (role:Role d c a b) (h:Fixed d c a b) :
    let z:=Xdiff c b in let w:=Ydiff c b in
    ((0<z -> -166*z <= 199*w /\ 2*w <= -z) /\
    (z<0 -> -166*(-z) <= 199*(-w) /\ 2*(-w) <= -(-z)))%Z.
Proof.
  assert (m:Reach d c b mid).
  { apply (other d c a b role h); vm_compute; intuition congruence. }
  assert (r:Reach d c b rightmost).
  { apply (other d c a b role h); vm_compute; intuition congruence. }
  pose proof (along _ _ _ _ _ (proj1 role) m r) as mr.
  pose proof (along _ _ _ _ _ (proj1 role) r m) as rm.
  unfold LowerEdge,leZ,Dot,Norm,addZ,mulZ,mag,castZ,xx,yy,mid,rightmost in mr,rm.
  cbn [fst snd] in mr,rm. lia.
Qed.

Lemma trade2 (x y z w:Z) (hx:(0<x)%Z) (hz:(0<z)%Z)
    (h1:(-149*x <= 640*y /\ 873*y <= -202*x)%Z) (h2:(-166*z <= 199*w /\ 2*w <= -z)%Z) :
    (0<x*z+y*w /\ 207259*Z.abs (x*w-y*z) <= 104720*(x*z+y*w))%Z.
Proof.
  pose proof (Z.mul_pos_pos x z hx hz).
  pose proof (Z.mul_pos_pos (-y) (-w) ltac:(lia) ltac:(lia)).
  pose proof (Z.mul_nonneg_nonneg (-z-2*w) x ltac:(lia) ltac:(lia)).
  pose proof (Z.mul_pos_pos (x+2*y) z ltac:(lia) hz).
  pose proof (Z.mul_nonneg_nonneg (-873*y-202*x) z ltac:(lia) ltac:(lia)).
  pose proof (Z.mul_nonneg_nonneg (166*z+199*w) (207259*x+104720*y) ltac:(lia) ltac:(lia)).
  assert (e:(199*(104720*(x*z+y*w)+207259*(x*w-y*z)) =
      67157*((-873*y-202*x)*z)+(166*z+199*w)*(207259*x+104720*y))%Z) by ring.
  assert (f:(x*w-y*z<0)%Z) by nia.
  rewrite Z.abs_neq by lia. nia.
Qed.

Lemma ordered2 (d:nat) (c a b:Spot) (role:Role d c a b) (h:Fixed d c a b) : Angle c a b.
Proof.
  pose proof (common_side_law _ _ _ _ role) as sg.
  pose proof (q_bounds d c a b role) as sq.
  pose proof (t_bounds d c a b role h) as st.
  pose (x:=Xdiff c a). pose (y:=Ydiff c a). pose (z:=Xdiff c b). pose (w:=Ydiff c b).
  change (0<x*z)%Z in sg.
  change (0<x*z+y*w /\ 207259*Z.abs (x*w-y*z)<=104720*(x*z+y*w))%Z.
  destruct (Z_lt_ge_dec 0 x) as [hx|hx].
  - assert (hz:(0<z)%Z) by nia. exact (trade2 x y z w hx hz (proj1 sq hx) (proj1 st hz)).
  - assert (hz:(z<0)%Z) by nia. assert (hn:(x<0)%Z) by nia.
    pose proof (trade2 (-x) (-y) (-z) (-w) ltac:(lia) ltac:(lia) (proj2 sq hn) (proj2 st hz)) as bound.
    now rewrite !Z.mul_opp_opp in bound.
Qed.

Theorem lower (d:nat) (c a b:Spot) (h:Fixed d c a b) : Angle c a b.
Proof.
  destruct (order_law _ _ _ _ (original_group _ _ _ _ h)) as [role|role].
  - exact (ordered2 _ _ _ _ role h).
  - assert (swap:Fixed d c b a).
    { destruct h as [pos [ha [hb ok]]]. split. exact pos. split. exact hb. split. exact ha.
      intros p e. destruct (ok p e) as [z [cell [l|r]]]; exists z; split; try exact cell.
      now right. now left. }
    pose proof (ordered2 d c b a role swap) as r.
    assert (p:Product c b a=Product c a b) by (unfold Product,addZ,mulZ;nia).
    assert (q:Area c b a=(-Area c a b)%Z) by (unfold Area,mulZ,subZ;nia).
    unfold Angle,mag in r. now rewrite p,q,Z.abs_opp in r.
Qed.

Definition knot : Spot := (34567933%Z,(-2251022)%Z).
Definition endA : Spot := ((-26706191)%Z,11926954%Z).
Definition endB : Spot := (5161106%Z,22279296%Z).

Theorem equality_at_corner :
    (207259*mag (Area knot endA endB) = 104720*Product knot endA endB)%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem witness : Fixed (523*100+60) knot endA endB.
Proof.
  split. unfold positive. apply Nat.lt_0_succ.
  split. discriminate. split. discriminate.
  intros p hp. apply in_points in hp.
  destruct hp as [e|[e|[e|[e|[e|[e|[e|e]]]]]]]; try contradiction; subst p.
  - exists ((-26706191)%Z,(11926954)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((-13063820)%Z,(8770300)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((6849310)%Z,(4162680)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((32646460)%Z,(-1806420)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((29766660)%Z,(1754060)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((19347020)%Z,(10445820)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((5161106)%Z,(22279296)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
Qed.

Theorem sharp : exists d c a b, Fixed d c a b /\
    (207259*mag (Area c a b) = 104720*Product c a b)%Z.
Proof. exists (523*100+60),knot,endA,endB. exact (conj witness equality_at_corner). Qed.
