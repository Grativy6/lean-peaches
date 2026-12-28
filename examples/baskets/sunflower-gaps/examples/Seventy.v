From Stdlib Require Import Arith ZArith List Lia.
Import ListNotations.
Require Import SunflowerGaps.

Definition report : Field := [((-202)%Z,(-67)%Z);((-236)%Z,(-150)%Z);((-249)%Z,168%Z);((-336)%Z,(-208)%Z);((-145)%Z,(-160)%Z);((-306)%Z,234%Z);((-253)%Z,(-241)%Z);((-175)%Z,220%Z);((-551)%Z,(-70)%Z);((-408)%Z,246%Z);((-238)%Z,293%Z);((-510)%Z,228%Z);((-92)%Z,242%Z);((-349)%Z,321%Z);(14%Z,85%Z);((-177)%Z,(-330)%Z);(34%Z,(-94)%Z);(47%Z,(-196)%Z);(79%Z,158%Z);((-645)%Z,(-238)%Z);((-332)%Z,(-426)%Z);(24%Z,(-288)%Z);(131%Z,80%Z);((-168)%Z,(-434)%Z);(132%Z,(-186)%Z);(112%Z,(-289)%Z);((-546)%Z,(-437)%Z);((-383)%Z,(-513)%Z);(114%Z,327%Z);((-203)%Z,(-533)%Z);(99%Z,426%Z);((-378)%Z,578%Z);((-262)%Z,625%Z);(325%Z,16%Z);((-238)%Z,(-622)%Z);((-468)%Z,598%Z);(292%Z,242%Z);(165%Z,(-458)%Z);((-349)%Z,661%Z);(369%Z,199%Z);(385%Z,(-190)%Z);((-179)%Z,(-721)%Z);(115%Z,615%Z);(367%Z,307%Z);(69%Z,(-650)%Z);(441%Z,(-100)%Z);(482%Z,(-180)%Z);(276%Z,(-586)%Z);(150%Z,(-711)%Z);((-6)%Z,(-797)%Z);(569%Z,34%Z);(528%Z,336%Z);((-74)%Z,850%Z);(356%Z,615%Z);(363%Z,(-621)%Z);((-71)%Z,(-887)%Z);(239%Z,(-758)%Z);(623%Z,(-35)%Z);(647%Z,88%Z);(660%Z,(-118)%Z);(398%Z,690%Z);(635%Z,(-320)%Z)].

Theorem size : lengthOf report = 62. Proof. reflexivity. Qed.
Theorem eligible : Admits (Lens 1000 300 0) report. Proof. vm_compute. reflexivity. Qed.
Theorem none_on_axis : hits report (Seam 300 1) = 0. Proof. vm_compute. reflexivity. Qed.
Theorem in_lens : Only (Lens 1000 300 0) (Seam 300 0) report.
Proof. split. exact eligible. vm_compute. discriminate. Qed.

Theorem no_split_only : forall e l, ~ Only (Seam 300 e) (Lens 1000 300 e) l.
Proof. intro e. apply (proj2 (no_split_only_law 1000 300 e)). unfold below, plus. lia. Qed.

Theorem too_early : ~ exists p, yes (ClosedBy 100 30 72 p).
Proof. intro h. pose proof (proj1 (pinch_law 100 30 72) h) as e. vm_compute in e. discriminate. Qed.

Theorem exact_witness : Attains 0 report 2.
Proof. exists 83%Z, (-34)%Z, (-28976)%Z. split. discriminate. vm_compute. reflexivity. Qed.
Theorem cell_witness : Attains 1 report 4.
Proof. exists 88%Z,380%Z,83452%Z. split. discriminate. vm_compute. reflexivity. Qed.
Theorem exact_scan : yes (Scan 0 0 report). Proof. vm_compute. reflexivity. Qed.
Theorem cell_scan : yes (Scan 1 2 report). Proof. vm_compute. reflexivity. Qed.

Theorem exact_ceiling : Ceiling 0 report 2. Proof. exact (bound_law 0 0 report exact_scan). Qed.
Theorem cell_ceiling : Ceiling 1 report 4. Proof. exact (bound_law 1 2 report cell_scan). Qed.
Theorem exact_price (f:nat) : CanExplain 0 report f <-> 60 <= f.
Proof.
  pose proof (threshold_law 0 report 2 f exact_ceiling exact_witness) as e.
  change (CanExplain 0 report f <-> 62 <= 2+f) in e. rewrite e. lia.
Qed.
Theorem cell_price (f:nat) : CanExplain 1 report f <-> 58 <= f.
Proof.
  pose proof (threshold_law 1 report 4 f cell_ceiling cell_witness) as e.
  change (CanExplain 1 report f <-> 62 <= 4+f) in e. rewrite e. lia.
Qed.
