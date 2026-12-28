(* Independent integer certificate for the one-sided square estimates.
   All coefficients of both translated differences are positive. *)
From Stdlib Require Import Arith PeanoNat ZArith List Lia.
Require Import PolynomialRows.
Require RowScale ShortPrice.
Import ListNotations.
Open Scope Z_scope.

Fixpoint eval (x:Z) (a:list Z) :=
  match a with []=>0 | c::cs=>c+x*eval x cs end.
Definition shift (n:Z) := 2*n-13.
Definition coeff : list Z := [57444510641;5648791680;284569900;11047680;385686;13440;140;0;1].
Definition value n := eval (shift n) coeff.
Definition base := 1371195958099968000.
Definition charge := 1483659018241.
Definition center (n:Z) := shift n*value n-charge.
Definition square (n:Z) := shift n^2*(65536*poly 16 n).
Definition huge := 70368744177664.

Definition above : list Z := [10883021385062533458324351788089002778735941087390335218055146870625258143169132061684414579909611393749587302690062180936089599;
  1852912632942906845838996864730818617132013073833233505100060919753684215471230735007781799547150410038534454206464;
  131530665839581610046178363101375502952659129479755796209968608085506683341108806843808304228405897216;
  5230296074909178288206283077116526620432788440493479382731082074630326335306136632350720;
  130012510407872129053886463075236482853320551937805544769130118998499366400;
  2110802972178876844546867131706575469277250488218889030759424;
  22491207571731104433371475946957447307407715328;
  152167024002759328855181458165760;
  594562106989155840;
  1024].
Definition below : list Z := [32439942585539182826299491623940217323975821663834007033444532477477195192518578446213001630495266226412932417181039030435840000;
  3687994488420972260030950705240624493643564188611885137452101566420791092799903275256841370686717249737265984307200;
  183433438528968453198152207707094033317412254399820279044131661667947455964243191496537330714855604224;
  5213491889690553006072531514306838175534896623050972357029939973227592858472249011732480;
  92610219754101477547183407619436956100086145394559542336646499125700853760;
  1052856302454841344566044722134505720449917479087869138042880;
  7480993975085747422119834837294658418315886592;
  30374662430071982006334054727680;
  53956239352135680].
Definition spare : list Z := [17075548115609583616;17496304630020745216;8317517679328431360;2445914737540775552;499101282572408816;75017338460861888;8594878993865528;765596784628104;53546173750927;2945797895040;126678391268;4190250064;103412218;1800960;19820;104].

Lemma scaled : base=65536*fact 16 /\ 2^60<=base.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.

Lemma sign x xs (pos:0<=x) (good:forallb (fun v=>0<=?v) xs=true) :
    0<=eval x xs.
Proof.
  induction xs as [|y ys ih];[apply Z.le_refl|].
  cbn [forallb] in good. rewrite Bool.andb_true_iff,Z.leb_le in good.
  cbn [eval]. apply Z.add_nonneg_nonneg; [tauto|apply Z.mul_nonneg_nonneg;[exact pos|apply ih;tauto]].
Qed.

Lemma strict x xs (pos:0<=x) (good:match xs with []=>false
    | a::s=>andb (0<?a) (forallb (fun v=>0<=?v) s) end=true) : 0<eval x xs.
Proof.
  destruct xs;[discriminate|]. rewrite Bool.andb_true_iff,Z.ltb_lt in good.
  pose proof (sign _ _ pos (proj2 good)). cbn [eval];nia.
Qed.

Ltac expand :=
  unfold value,coeff,shift;
  cbn [eval poly falling Z.of_nat Pos.of_succ_nat Pos.succ];ring.

Lemma lower_identity x : let n:=x+huge in square n-center n^2=eval x above.
Proof. cbn zeta. unfold square,center,charge,huge,above. expand. Qed.
Lemma upper_identity x : let n:=x+huge in (center n+1)^2-square n=eval x below.
Proof. cbn zeta. unfold square,center,charge,huge,below. expand. Qed.

Lemma slack x : (x+16)^16 - poly 16 (x+16)=eval x spare.
Proof.
  unfold spare;cbn [eval poly falling Z.of_nat Pos.of_succ_nat Pos.succ];ring.
Qed.

Lemma predecessor x f z d (size:0<x) (pos:0<d) (fp:0<f)
    (room:d*charge<=x)
    (lo:(x*f-charge)^2<x^2*z) (hi:x^2*z<(x*f-charge+1)^2) :
    Z.sqrt (z*d^2)=d*f-1.
Proof.
  assert (a:0<=d*f-1) by nia.
  assert (b:0<=x*f-charge) by (unfold charge in *;nia).
  assert (p:x*(d*f-1)<=d*(x*f-charge)) by nia.
  assert (left:(d*f-1)^2<=z*d^2).
  { apply (proj2 (Z.mul_le_mono_pos_l _ _ (x^2) ltac:(nia))).
    pose proof (proj1 (Z.pow_le_mono_l_iff (x*(d*f-1)) (d*(x*f-charge)) 2 ltac:(nia) ltac:(nia) ltac:(lia)) p).
    pose proof (Z.mul_le_mono_nonneg_l _ _ (d^2) ltac:(nia) (Z.lt_le_incl _ _ lo)).
    rewrite !Z.pow_mul_l in H.
    replace (x^2*(z*d^2)) with (d^2*(x^2*z)) by ring.
    exact (Z.le_trans _ _ _ H H0). }
  assert (strict:x*f-charge+1<x*f) by (unfold charge;lia).
  assert (high:z<f^2).
  { apply (proj2 (Z.mul_lt_mono_pos_l (x^2) _ _ ltac:(nia))).
    pose proof (Z.pow_lt_mono_l (x*f-charge+1) (x*f) 2 ltac:(lia) ltac:(lia)) as better.
    rewrite <-Z.pow_mul_l. exact (Z.lt_trans _ _ _ hi better). }
  apply Z.sqrt_unique. unfold Z.succ. split;[rewrite <-Z.pow_2_r;exact left|].
  pose proof (proj1 (Z.mul_lt_mono_pos_r (d^2) _ _ ltac:(nia)) high) as endpt.
  replace (d*f-1+1) with (d*f) by ring. rewrite <-Z.pow_2_r,Z.pow_mul_l,(Z.mul_comm (d^2)). exact endpt.
Qed.

Lemma substitute n b (power:Z.of_nat (RowScale.ways n 16)=2^b) :
    65536*poly 16 (Z.of_nat n)=base*2^b.
Proof. rewrite poly_eq,power,(proj1 scaled);ring. Qed.

Definition root b t := Z.sqrt (base*2^b*(2^t)^2).

Theorem signal n b (live:2^105<=Z.of_nat n)
    (power:Z.of_nat (RowScale.ways n 16)=2^b) :
    root b 64=2^64*value (Z.of_nat n)-1.
Proof.
  set (x:=Z.of_nat n) in *.
  assert (pos:0<x-huge) by (unfold huge;lia).
  pose proof (lower_identity (x-huge)) as left.
  pose proof (upper_identity (x-huge)) as right.
  cbn zeta in left,right. replace (x-huge+huge) with x in left,right by ring.
  assert (a:0<eval (x-huge) above) by (apply strict;[lia|vm_compute;reflexivity]).
  assert (c:0<eval (x-huge) below) by (apply strict;[lia|vm_compute;reflexivity]).
  unfold square,center in left,right.
  pose proof (substitute _ _ power) as sub. fold x in sub. rewrite sub in left,right.
  unfold root. apply (predecessor (shift x));try lia.
  - unfold shift;lia.
  - apply strict;[unfold shift;lia|vm_compute;reflexivity].
  - unfold charge,shift;lia.
Qed.

Theorem size_bound n b u (live:16<=Z.of_nat n) (bpos:0<=b) (upos:0<=u)
    (power:Z.of_nat (RowScale.ways n 16)=2^b) (low:Z.of_nat n<2^u) : b+44<16*u.
Proof.
  pose proof (slack (Z.of_nat n-16)) as eq.
  replace (Z.of_nat n-16+16) with (Z.of_nat n) in eq by ring.
  assert (pos:0<eval (Z.of_nat n-16) spare) by (apply strict;[lia|vm_compute;reflexivity]).
  pose proof (substitute _ _ power) as sub. pose proof (proj2 scaled) as coeff.
  pose proof (Z.pow_lt_mono_l (Z.of_nat n) (2^u) 16 ltac:(lia) ltac:(lia)) as size.
  pose proof (Z.mul_le_mono_nonneg_r _ _ (2^b) (Z.pow_nonneg 2 b ltac:(lia)) coeff).
  assert (ok:2^(60+b)<2^(16+u*16)).
  { rewrite !Z.pow_add_r,Z.pow_mul_r by lia. change (2^16) with 65536. lia. }
  apply (proj2 (Z.pow_lt_mono_r_iff 2 _ (16+u*16) ltac:(lia) ltac:(lia))) in ok. lia.
Qed.
