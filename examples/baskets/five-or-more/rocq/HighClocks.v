From Stdlib Require Import ZArith Reals Lra Lia.
Require Import Guard BandCases DialSets OneEllipse ArcBox EverySquare SevenExactly.
Open Scope Z_scope.
Local Abbreviation K := R.
Definition centerI (x y:Z) : Report := (x,y).
Definition twice (p:Report) : Report := (2*fst p,2*snd p).
Definition secure := BandCases.passes.
Definition ratio (x y:Z) : K := (IZR x / IZR y)%R.

Definition p100 : Report :=
  centerI 8440447670511 (-866180301128).

Definition p101 : Report :=
  centerI 8442286561037 (-865427474060).

Definition p102 : Report :=
  centerI 8446163200735 (-863841281942).

Definition p103 : Report :=
  centerI 8449531104290 (-862464207746).

Definition p104 : Report :=
  centerI 8451368066375 (-861713483130).

Definition p110 : Report :=
  centerI 84403836646411 (-8662065094242).

Definition p111 : Report :=
  centerI 84417632971072 (-8656416669761).

Definition p112 : Report :=
  centerI 84452859794477 (-8642001081360).

Definition p113 : Report :=
  centerI 84495299985709 (-8624646597074).

Definition p114 : Report :=
  centerI 84514322238744 (-8616872682074).

Definition p120 : Report :=
  centerI 422019183232053 (-43310325471212).

Definition p121 : Report :=
  centerI 422088164855358 (-43282083348803).

Definition p122 : Report :=
  centerI 422264298972387 (-43210005406802).

Definition p123 : Report :=
  centerI 422476499928543 (-43123232985368).

Definition p124 : Report :=
  centerI 422571611193718 (-43084363410369).

Definition t100 : K :=
  ratio 58 10000.

Definition t101 : K :=
  ratio 1724 10000.

Definition t102 : K :=
  ratio 5234 10000.

Definition t103 : K :=
  ratio 8281 10000.

Definition t104 : K :=
  ratio 9942 10000.

Definition t110 : K :=
  ratio 0 1000.

Definition t111 : K :=
  ratio 125 1000.

Definition t112 : K :=
  ratio 444 1000.

Definition t113 : K :=
  ratio 828 1000.

Definition t114 : K :=
  ratio 1000 1000.

Theorem tens_law : secure (twice p100) (twice p101) (twice p102) (twice p103) (twice p104).
Proof.
  unfold secure,BandCases.passes,BandCases.convex,BandCases.positiveT,BandCases.steps,
    BandCases.increases,BandCases.bothI,BandCases.sideI. repeat split;vm_compute;reflexivity.
Qed.

Theorem elevens_law : secure (twice p110) (twice p111) (twice p112) (twice p113) (twice p114).
Proof.
  unfold secure,BandCases.passes,BandCases.convex,BandCases.positiveT,BandCases.steps,
    BandCases.increases,BandCases.bothI,BandCases.sideI. repeat split;vm_compute;reflexivity.
Qed.

Theorem fine_law : secure p120 p121 p122 p123 p124.
Proof.
  unfold secure,BandCases.passes,BandCases.convex,BandCases.positiveT,BandCases.steps,
    BandCases.increases,BandCases.bothI,BandCases.sideI. repeat split;vm_compute;reflexivity.
Qed.

Open Scope R_scope.
Theorem apply_law {p q r s t:Report}
    (h:secure (twice p) (twice q) (twice r) (twice s) (twice t)) : OnlyHyperbolas p q r s t.
Proof.
  intros a b c d e g nz [p0 [h1 h2]] [q0 [i1 i2]] [r0 [j1 j2]] [s0 [k1 k2]] [t0 [l1 l2]].
  pose proof (BandCases.box_law h h1 i1 j1 k1 l1) as cert.
  refine (OneEllipse.anchor_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rlt
      Rmult_lt_0_compat _ Rmult_integral_contrapositive_currified _ _ _ p0 q0 r0 s0 t0 a b c d e g cert nz h2 i2 j2 k2 l2).
  all:intros;nra.
Qed.

Theorem eight_law : Possible 8.
Proof.
  exists (atTick s80),(atTick s81),(atTick s82),(atTick s83),(atTick s84),(coarse s80),(coarse s81),(coarse s82),(coarse s83),(coarse s84).
  do 9 (split;[unfold atTick,s80,s81,s82,s83,s84,mark,moment,coarse,step;try unfold Correct,InCell,posX,posY,numerX,numerY,denom;
    try replace (scale 8) with 100000000%Z by reflexivity;cbn [fst snd];repeat split;lra|]).
  apply apply_law. exact (proj1 eight_corner).
Qed.

Theorem nine_law : Possible 9.
Proof.
  exists (atTick s90),(atTick s91),(atTick s92),(atTick s93),(atTick s94),(coarse s90),(coarse s91),(coarse s92),(coarse s93),(coarse s94).
  do 9 (split;[unfold atTick,s90,s91,s92,s93,s94,mark,moment,coarse,step;try unfold Correct,InCell,posX,posY,numerX,numerY,denom;
    try replace (scale 9) with 1000000000%Z by reflexivity;cbn [fst snd];repeat split;lra|]).
  apply apply_law. exact (proj1 nine_corner).
Qed.

Theorem ten_law : Possible 10.
Proof.
  exists t100,t101,t102,t103,t104,p100,p101,p102,p103,p104.
  do 9 (split;[unfold t100,t101,t102,t103,t104,ratio,p100,p101,p102,p103,p104,centerI;try unfold Correct,InCell,posX,posY,numerX,numerY,denom;
    try replace (scale 10) with 10000000000%Z by reflexivity;cbn [fst snd];repeat split;lra|]).
  apply apply_law. exact tens_law.
Qed.

Theorem eleven_law : Possible 11.
Proof.
  exists t110,t111,t112,t113,t114,p110,p111,p112,p113,p114.
  do 9 (split;[unfold t110,t111,t112,t113,t114,ratio,p110,p111,p112,p113,p114,centerI;try unfold Correct,InCell,posX,posY,numerX,numerY,denom;
    try replace (scale 11) with 100000000000%Z by reflexivity;cbn [fst snd];repeat split;lra|]).
  apply apply_law. exact elevens_law.
Qed.
