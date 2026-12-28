(* Two independent polynomial identities. Carry the original integer
   scales. Check the signs of each Horner tail at the certified boundary. *)
From Stdlib Require Import ZArith Lia List Arith.
Require Import PolynomialRows.
Require RowScale ShortPrice.
Open Scope Z_scope.
Open Scope bool_scope.
Import ListNotations.

Fixpoint eval (x:Z) (cs:list Z) : Z :=
   match cs with []=>0 | c::xs=>c+x*eval x xs end.
Fixpoint good (x:Z) (cs:list Z) :=
   match cs with []=>true | _::xs=>(0<=?eval x cs) && good x xs end.
Definition hot x cs := good x cs && (0<?eval x cs).

Lemma follow x y cs (pos:0<=x<=y) (ok:good x cs=true) :
    0<=eval x cs /\ eval x cs<=eval y cs.
Proof.
  induction cs as [|c cs ih];[cbn [eval];lia|].
  cbn [good] in ok. rewrite Bool.andb_true_iff,Z.leb_le in ok.
  specialize (ih (proj2 ok)). split;[exact (proj1 ok)|].
  cbn [eval];nia.
Qed.
Lemma strict x y cs (pos:0<=x<=y) (ok:hot x cs=true) : 0<eval y cs.
Proof.
  unfold hot in ok. rewrite Bool.andb_true_iff,Z.ltb_lt in ok.
  pose proof (follow _ _ _ pos (proj1 ok)). lia.
Qed.
Definition scaled (k:nat) n := bits (3*k)*poly k n.
Definition Sane k c y (F R T:list Z) :=
   (forall n, eval n F ^2-scaled k n = eval n R) /\
   (forall n, eval n F-2^64*eval n R=eval n T) /\
   hot y F=true /\ hot y R=true /\ hot y T=true /\
   (forall n:Z, exists t,eval n F=bits c*(2*t+1)).

Definition fit18 : list Z := [-459861113443018752;38163345007915008;1163005974872064;1473745978261504;-300002157527040;49187486957568;-4652380717056;276069089280;-9059696640;134217728].
Definition gap18 : list Z := [211356908745711348815799833019285504;-35176505833668194730502226844844032;348286873608327946771954566955008;-1256806226317612119721754197229568;374323455785295783673875419627520;-56505907756157692364833507246080;6035315690164073361264347185152;-326629033341974747038240210944;9710625654169826877385998336].
Definition slack18 : list Z := [-3898846803842521324089975159124685023918043093971593216;648892000521028241553014480142258677492943345181470720;-6424758821685251189556189236292577826966084150820864;23183982807125676873872759055717162686823232675643392;-6905048989657884370997112734298127148968347091599360;1042350019030480499046278477991727269170431260622848;-111331923940500392675466357782544558957158033522688;6025242185102552205483647977973676290659565174784;-179129426238069191811143520337085331512141807616;134217728].
Definition change18 : list Z := [-112270779649175;9317222902323;283937005584;359801264224;-73242714240;12008663808;-1135835136;67399680;-2211840;32768].

Lemma save18 : Sane 18 11 (bits 200) fit18 gap18 slack18.
Proof.
  unfold Sane. split;[|split;[|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|]]]]].
  - intro n. unfold fit18,gap18,scaled.
    change (bits (3*18)) with 18014398509481984.
    cbn [eval poly falling Z.of_nat Pos.of_succ_nat Pos.succ];ring.
  - intro n. unfold fit18,gap18,slack18.
    change (2^64) with 18446744073709551616. cbn [eval];ring.
  - intro n. exists (eval n change18). unfold fit18,change18. change (bits 11) with 2048. cbn [eval];ring.
Qed.

Definition fit20 : list Z := [-520446349540327424000;-1459441525871083520;1152906293845950464;-146967469951549440;58904510096998400;-9506853738250240;1078413137805312;-77191299727360;3516504473600;-91268055040;1073741824].
Definition gap20 : list Z := [270861597804808843431390644245217935360000;1517246161981550650889384481681047552000;-1198839958655101209744022839601659904000;149838604673006198451635817935798272000;-59934709376472360027735059014352896000;9598562413799719585304388395073536000;-1033769713635151906405716932427776000;69548369234788290696693759868928000;-2684462321156123692863034753024000;50379267357605323369372188672000].
Definition slack20 : list Z := [-4996514574101357627900734516305959724447373053936411869184000;-27988251646891731870746852392592455602510728424620315115520;22114693902647192122049783413615975867255168479459450814464;-2764034392764685418464891501351068760999616271617559101440;1105600244999945802882510130924332722161933777061176934400;-177062224322891226141264196259812311244777708761372426240;19069685338579658684825988826173475629615417677223821312;-1282940968017994604599745370639949664035935001887375360;49519589413883311817043497285705344802427856591257600;-929333451566735060903699718203194342433765762007040;1073741824].
Definition change20 : list Z := [-1938813736813;-5436843358;4294910631;-547496490;219436400;-35415790;4017402;-287560;13100;-340;4].

Lemma save20 : Sane 20 27 (bits 216) fit20 gap20 slack20.
Proof.
  unfold Sane. split;[|split;[|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|]]]]].
  - intro n. unfold fit20,gap20,scaled.
    change (bits (3*20)) with 1152921504606846976.
    cbn [eval poly falling Z.of_nat Pos.of_succ_nat Pos.succ];ring.
  - intro n. unfold fit20,gap20,slack20.
    change (2^64) with 18446744073709551616. cbn [eval];ring.
  -
    intro n. assert (even:exists j,n*(n+1)=2*j).
    { pose proof (Z.div_mod n 2 ltac:(lia)). pose proof (Z.mod_pos_bound n 2 ltac:(lia)).
      destruct (Z.eq_dec (n mod 2) 0).
      - exists ((n/2)*(n+1));nia.
      - exists (n*(n/2+1)). replace (n+1) with (2*(n/2+1)) by lia;ring. }
    destruct even as [j e].
    exists (eval n change20+j). unfold fit20,change20. change (bits 27) with 134217728. cbn [eval].
    match goal with |- ?u = ?v =>
      transitivity (v+134217728*(n*(n+1)-2*j));[ring|rewrite e;ring] end.
Qed.


Definition word k b d := Z.sqrt (bits (3*k)*fact k*2^b*(2^d)^2).

Lemma neighbor y z (pos:0<y) (small:0<z) (tight:z<=y) :
    Z.sqrt (y^2-z)=y-1.
Proof.
  apply Z.sqrt_unique. unfold Z.succ;nia.
Qed.

Lemma move f r s (fp:0<f) (rp:0<r) (limit:0<f-2^64*r)
    (law:f^2-s=r) : Z.sqrt (s*(2^64)^2)=2^64*f-1.
Proof.
  replace (s*(2^64)^2) with ((2^64*f)^2-(2^64)^2*r) by (rewrite <-law;ring).
  apply neighbor;[apply Z.mul_pos_pos;lia|apply Z.mul_pos_pos;lia|].
  replace ((2^64)^2*r) with (2^64*(2^64*r)) by ring.
  apply Z.mul_le_mono_nonneg_l;lia.
Qed.

Theorem value_at k n b c y F R T (pos:0<y) (large:y<=Z.of_nat n)
    (price:Z.of_nat (RowScale.ways n k)=2^b) (checks:Sane k c y F R T) :
    word k b 64=2^64*eval (Z.of_nat n) F-1.
Proof.
  destruct checks as [diff [room [A [B [C step]]]]].
  unfold word. apply move with (r:=eval (Z.of_nat n) R).
  - apply (strict y);[lia|exact A].
  - apply (strict y);[lia|exact B].
  - rewrite room. apply (strict y);[lia|exact C].
  - specialize (diff (Z.of_nat n)). unfold scaled in diff.
    rewrite poly_eq,price,Z.mul_assoc in diff. exact diff.
Qed.

Theorem deep k n b c y F R T (pos:0<y) (large:y<=Z.of_nat n)
    (price:Z.of_nat (RowScale.ways n k)=2^b) (checks:Sane k c y F R T) :
    (bits (64+c)|word k b 64+1).
Proof.
  pose proof (value_at _ _ _ _ _ _ _ _ pos large price checks) as v.
  destruct checks as [_ [_ [_ [_ [_ step]]]]]. destruct (step (Z.of_nat n)) as [t eq].
  exists (2*t+1). rewrite concat,v,eq. change (bits 64) with (2^64). ring.
Qed.
