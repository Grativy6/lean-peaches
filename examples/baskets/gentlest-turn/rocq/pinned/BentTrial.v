From Stdlib Require Import Arith ZArith List Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend.

Definition report : Field := [((-249)%Z,168%Z);((-202)%Z,(-67)%Z);((-236)%Z,(-150)%Z);((-336)%Z,(-208)%Z);((-145)%Z,(-160)%Z);((-253)%Z,(-241)%Z);((-551)%Z,(-70)%Z);((-408)%Z,246%Z);((-238)%Z,293%Z);((-510)%Z,228%Z);((-92)%Z,242%Z);((-349)%Z,321%Z);((-177)%Z,(-330)%Z);(34%Z,(-94)%Z);(47%Z,(-196)%Z);(79%Z,158%Z);((-645)%Z,(-238)%Z);((-332)%Z,(-426)%Z);(24%Z,(-288)%Z);(131%Z,80%Z);(132%Z,(-186)%Z);(112%Z,(-289)%Z);((-546)%Z,(-437)%Z);((-383)%Z,(-513)%Z);((-203)%Z,(-533)%Z);(99%Z,426%Z);((-378)%Z,578%Z);((-262)%Z,625%Z);(325%Z,16%Z);((-238)%Z,(-622)%Z);((-468)%Z,598%Z);(292%Z,242%Z);(165%Z,(-458)%Z);((-349)%Z,661%Z);(369%Z,199%Z);(385%Z,(-190)%Z);((-179)%Z,(-721)%Z);(115%Z,615%Z);(367%Z,307%Z);(69%Z,(-650)%Z);(441%Z,(-100)%Z);(482%Z,(-180)%Z);(276%Z,(-586)%Z);((-175)%Z,220%Z);(150%Z,(-711)%Z);((-6)%Z,(-797)%Z);(569%Z,34%Z);(528%Z,336%Z);((-74)%Z,850%Z);(14%Z,85%Z);((-168)%Z,(-434)%Z);(114%Z,327%Z);(356%Z,615%Z);(363%Z,(-621)%Z);((-71)%Z,(-887)%Z);((-306)%Z,234%Z);(239%Z,(-758)%Z);(623%Z,(-35)%Z);(647%Z,88%Z);(660%Z,(-118)%Z);(398%Z,690%Z);(635%Z,(-320)%Z)].
Definition quartet : Field := [((-510)%Z,228%Z);((-249)%Z,168%Z);(131%Z,80%Z);(623%Z,(-35)%Z)].
Definition seven : Field := quartet ++ [(569%Z,34%Z);(369%Z,199%Z);(99%Z,426%Z)].
Definition four : Field := [(115%Z,615%Z);(356%Z,615%Z);((-238)%Z,293%Z);((-238)%Z,(-622)%Z)].
Definition c7 : Spot := (8882240%Z,(-580059)%Z).
Definition a7 : Spot := ((-6860495)%Z,3065627%Z).
Definition b7 : Spot := (1324875%Z,5723105%Z).
Definition c4 : Spot := ((-238)%Z,615%Z).
Definition a4 : Spot := (356%Z,615%Z).
Definition b4 : Spot := ((-238)%Z,(-622)%Z).

Theorem size : lengthOf report = 62. Proof. reflexivity. Qed.
Theorem marked : hits report (inMask quartet) = 4. Proof. vm_compute. reflexivity. Qed.
Theorem round_count : hits report (inMask seven) = 7. Proof. vm_compute. reflexivity. Qed.
Theorem exact_count : hits report (inMask four) = 4. Proof. vm_compute. reflexivity. Qed.

Definition testFour : Field := [(14%Z,85%Z);((-645)%Z,(-238)%Z);(635%Z,(-320)%Z);((-74)%Z,850%Z)].
Theorem chosen_in_report : hits report (inMask testFour) = 4. Proof. vm_compute. reflexivity. Qed.
Theorem chosen (w:nat) (hw:w<=1) : ~ FitsAll w testFour.
Proof.
  intros [m [bend all]]. pose proof (proj1 (support_law _ _) all) as ok.
  assert (h1 : yes (m (14%Z,85%Z))) by (apply ok; now left).
  assert (h2 : yes (m ((-645)%Z,(-238)%Z))) by (apply ok; right; now left).
  assert (h3 : yes (m (635%Z,(-320)%Z))) by (apply ok; right; right; now left).
  assert (h4 : yes (m ((-74)%Z,850%Z))) by (apply ok; right; right; right; now left).
  destruct (edge_law _ _ _ bend h1) as [u [v [pos edge]]].
  pose proof (edge _ h2) as west. pose proof (edge _ h3) as east. pose proof (edge _ h4) as north.
  assert (bound : (mulZ (castZ w) (Norm u v) <= Norm u v)%Z).
  { unfold mulZ,castZ,Norm,addZ,mag. pose proof (Z.abs_nonneg u). pose proof (Z.abs_nonneg v). nia. }
  unfold LowerEdge,leZ,Dot,addZ,xx,yy in west,east,north.
  cbn [fst snd] in west,east,north.
  unfold Proper,deny,eqZ,zz,Norm,mag,addZ in pos.
  unfold mulZ,Norm,mag,addZ in west,east,north,bound. lia.
Qed.

Theorem chosen_rounded : ~ FitsAll 1 testFour. Proof. apply chosen. lia. Qed.
Theorem chosen_exact : ~ FitsAll 0 testFour. Proof. apply chosen. lia. Qed.

Lemma in_points (l:Field) (p:Spot) (h:yes (inMask l p)) : In p l.
Proof. unfold yes,inMask in h. destruct (in_dec spotEq p l). assumption. discriminate. Qed.

Theorem straight_four : OneLine 1 (inMask quartet).
Proof.
  exists 88%Z,380%Z,83452%Z. split. discriminate.
  intros p hp. apply in_points in hp.
  destruct hp as [e|[e|[e|[e|e]]]]; try contradiction; subst p; vm_compute; reflexivity.
Qed.

Theorem round_corner : Corner 1 (inMask seven).
Proof.
  exists (1345*10), c7,a7,b7. split. discriminate. split. unfold positive. apply Nat.lt_0_succ.
  split. discriminate. split. discriminate.
  intros p hp. apply in_points in hp.
  destruct hp as [e|[e|[e|[e|[e|[e|[e|e]]]]]]]; try contradiction; subst p.
  - exists ((-6860495)%Z,(3065627)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((-3354805)%Z,(2253783)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((1756195)%Z,(1070183)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((8385105)%Z,(-464933)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((7646375)%Z,(450705)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((4969725)%Z,(2683145)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((1324875)%Z,(5723105)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
Qed.

Theorem exact_corner : Corner 0 (inMask four).
Proof.
  exists 1,c4,a4,b4. split. discriminate. split. unfold positive. lia.
  split. discriminate. split. discriminate.
  intros p hp. apply in_points in hp.
  exists p. split.
  - unfold Cell,Within,both,leZ,mag,double,subZ,mulZ,castZ,prod. split; nia.
  - destruct hp as [e|[e|[e|[e|e]]]]; try contradiction; subst p;
      unfold either,Segment,both,inRange,OnLine,eqZ; vm_compute; intuition discriminate.
Qed.

Theorem round_lower : Reaches 1 report 7.
Proof. exists (inMask seven). exact (conj round_corner round_count). Qed.
Theorem exact_lower : Reaches 0 report 4.
Proof. exists (inMask four). exact (conj exact_corner exact_count). Qed.

Theorem exact_scan : yes (Scan 0 0 report). Proof. vm_compute. reflexivity. Qed.
Theorem round_scan : yes (FlagTest 1 1 (inMask quartet) report). Proof. vm_compute. reflexivity. Qed.

Theorem scarce : Rare 1 report 3 (inMask quartet). Proof. exact (flag_law 1 1 _ report round_scan). Qed.
Theorem round_cap : Cap 1 report 7.
Proof. exact (bottleneck_law 1 report 3 4 _ scarce ltac:(unfold below;rewrite marked;lia) ltac:(unfold below;lia)). Qed.
Theorem exact_cap : Cap 0 report 4.
Proof. exact (double_law 0 report 2 (bound_law 0 0 report exact_scan)). Qed.

Theorem round_limit (k:nat) : PossibleSize 1 report k <-> k <= 7.
Proof. exact (guarantee_law 1 report 7 k round_cap round_lower). Qed.
Theorem exact_limit (k:nat) : PossibleSize 0 report k <-> k <= 4.
Proof. exact (guarantee_law 0 report 4 k exact_cap exact_lower). Qed.

Theorem eighth : ~ PossibleSize 1 report 8.
Proof. rewrite round_limit. lia. Qed.
Theorem fifth : ~ PossibleSize 0 report 5.
Proof. rewrite exact_limit. lia. Qed.

Theorem round_exceptions (k:nat) : Allowance 1 report k <-> 55 <= k.
Proof.
  pose proof (loss_law 1 report 7 k round_cap round_lower) as h.
  change (Allowance 1 report k <-> 62 <= 7+k) in h. rewrite h. lia.
Qed.
Theorem exact_exceptions (k:nat) : Allowance 0 report k <-> 58 <= k.
Proof.
  pose proof (loss_law 0 report 4 k exact_cap exact_lower) as h.
  change (Allowance 0 report k <-> 62 <= 4+k) in h. rewrite h. lia.
Qed.
