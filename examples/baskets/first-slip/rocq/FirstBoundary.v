From Stdlib Require Import ZArith Reals Lia Lra.
Require Import TenGuard TenReports ClockData ClockSigns FirstSlip.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation inject := IZR.
Definition Aleg (t : K) :=
  640*(1396*inject unitTime)+497*t.

Definition Arise (t : K) :=
  149*(1396*inject unitTime)-497*t.

Definition Bleg (t : K) :=
  395*(1396*inject unitTime)+497*t.

Definition Brise (t : K) :=
  439*(1396*inject unitTime)-497*t.

Definition Larm (t : K) :=
  308*Aleg t-379*Arise t.

Definition Rarm (t : K) :=
  874*Brise t+1078*Bleg t.

Definition leftX (t : K) :=
  Bleg t*Larm t+Aleg t*Rarm t.

Definition leftY (t : K) :=
  Brise t*Larm t-Arise t*Rarm t.

Definition divider (t : K) :=
  2*(Aleg t*Brise t+Arise t*Bleg t).

Theorem source_law (t:K) :
    original coordX t=leftX t /\ original coordY t=leftY t /\ original coordD t=divider t.
Proof.
  unfold original,coordX,coordY,coordD,leftX,leftY,divider,Larm,Rarm,Aleg,Arise,Bleg,Brise.
  cbn [pc pl ps poly fst snd]. repeat split;ring.
Qed.

Theorem bands_law (p:Poly) (i z:Zed) (h:K) :
    value (lowGap p i z) h =
      inject (2*tenScale)*value (curve p i) h - inject (2*z-1)*value (curve coordD i) h /\
    value (highGap p i z) h =
      inject (2*z+1)*value (curve coordD i) h - inject (2*tenScale)*value (curve p i) h.
Proof.
  unfold lowGap,highGap. rewrite !combine_law.
  repeat first [rewrite mult_IZR | rewrite plus_IZR | rewrite minus_IZR]. split;ring.
Qed.

Theorem rounding_law (p:Poly) (i z:Zed) (h:K) :
    ReportsAt p i z h <->
    inject (2*z-1)*original coordD (inject (nominal i)+h) <=
        inject (2*tenScale)*original p (inject (nominal i)+h) /\
    inject (2*tenScale)*original p (inject (nominal i)+h) <=
        inject (2*z+1)*original coordD (inject (nominal i)+h).
Proof.
  destruct (bands_law p i z h) as [a b]. unfold ReportsAt.
  rewrite a,b,!shift_law. split;intros [s t];split;lra.
Qed.

Theorem radix_law :
    let m:=1000000000000000000%Z in
    let i:=18873031171443297069%Z in
    (0 < offset*m*m - rate*i*m - bow*i*i)%Z /\
    (offset*m*m - rate*(i+1)*m - bow*(i+1)*(i+1) < 0)%Z.
Proof. split;reflexivity. Qed.

Theorem root_law (d s:K) (hd:0<=d) (hs:inject rate <= s)
    (sq:s*s = inject rate * inject rate + 4*inject offset*inject bow) :
    Safe d <-> (s+inject rate)*d < 2*inject offset.
Proof.
  set (a:=inject offset). set (b:=inject rate). set (c:=inject bow).
  assert (ha:0<a) by (apply cast_positive;reflexivity).
  assert (hb:0<b) by (apply cast_positive;reflexivity).
  fold a b c in sq. fold b in hs. assert (up:0<2*a+(s-b)*d) by nra.
  assert (factor:(2*a-(s+b)*d)*(2*a+(s-b)*d)=4*a*budget d).
  { replace ((2*a-(s+b)*d)*(2*a+(s-b)*d)) with
      (4*a*(a-b*d-c*d*d)+(b*b+4*a*c-s*s)*d*d) by ring.
    rewrite sq. unfold budget. fold a b c. ring. }
  rewrite (exact_law d hd). split.
  - intro h. assert (0<4*a*budget d) by (apply Rmult_lt_0_compat;lra).
    rewrite <-factor in H. nra.
  - intro h. assert (0<(2*a-(s+b)*d)*(2*a+(s-b)*d)) by (apply Rmult_lt_0_compat;lra).
    rewrite factor in H. nra.
Qed.

Definition crossing := 2*inject offset /
    (sqrt (inject rate*inject rate+4*inject offset*inject bow)+inject rate).

Theorem real_cutoff (d:R) (hd:0<=d) : Safe d <-> d<crossing.
Proof.
  set (a:=inject offset). set (b:=inject rate). set (c:=inject bow).
  assert (ha:0<a) by (apply cast_positive;reflexivity).
  assert (hb:0<b) by (apply cast_positive;reflexivity).
  assert (hc:0<c) by (apply cast_positive;reflexivity).
  set (s:=sqrt (b*b+4*a*c)).
  assert (hs:0<=s) by apply sqrt_pos.
  assert (sq:s*s=b*b+4*a*c) by (apply sqrt_sqrt;nra).
  assert (le:b<=s) by nra.
  rewrite (root_law d s hd le sq).
  unfold crossing. fold a b c s. rewrite Rmult_comm.
  split;intro h.
  - apply (Rmult_lt_reg_r (s+b));[lra|].
    replace (2*a/(s+b)*(s+b)) with (2*a) by (field;lra). exact h.
  - apply (Rmult_lt_compat_r (s+b)) in h;[|lra].
    replace (2*a/(s+b)*(s+b)) with (2*a) in h by (field;lra). exact h.
Qed.
