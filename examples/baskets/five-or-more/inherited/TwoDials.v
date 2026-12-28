From Stdlib Require Import ZArith Lia List Bool.
Require Import Guard Reports Precision.
Open Scope Z_scope.
Definition Ticks := list Zed.
Definition eqB (a b : Zed) := Z.eqb a b.
Definition ltB (a b : Zed) := Z.ltb a b.
Definition andB (a b : bool) := andb a b.
Definition chooseZ (p : bool) (x y : Zed) := if p then x else y.
Definition eachB (g : Zed -> bool) (L : Ticks) := forallb g L.
Definition nilT : Ticks := nil.
Definition tickT (i : Zed) (L : Ticks) := cons i L.

Definition thirteen : Ticks :=
  tickT 0 (tickT 4 (tickT 8 (tickT 12 (tickT 16 (tickT 20 (tickT 24 (tickT 28 (tickT 32 (tickT 36 (tickT 40 (tickT 44 (tickT 48 (nilT))))))))))))).

Definition seventeen : Ticks :=
  tickT 0 (tickT 3 (tickT 6 (tickT 9 (tickT 12 (tickT 15 (tickT 18 (tickT 21 (tickT 24 (tickT 27 (tickT 30 (tickT 33 (tickT 36 (tickT 39 (tickT 42 (tickT 45 (tickT 48 (nilT))))))))))))))))).

Definition pooled : Ticks :=
  tickT 0 (tickT 3 (tickT 4 (tickT 6 (tickT 8 (tickT 9 (tickT 12 (tickT 15 (tickT 16 (tickT 18 (tickT 20 (tickT 21 (tickT 24 (tickT 27 (tickT 28 (tickT 30 (tickT 32 (tickT 33 (tickT 36 (tickT 39 (tickT 40 (tickT 42 (tickT 44 (tickT 45 (tickT 48 (nilT))))))))))))))))))))))))).

Definition longRetained (i : Zed) :=
  67008 - 497*i.

Definition longARun (i : Zed) :=
  641*67008 - longRetained i.

Definition longARise (i : Zed) :=
  148*67008 + longRetained i.

Definition longBRun (i : Zed) :=
  396*67008 - longRetained i.

Definition longBRise (i : Zed) :=
  438*67008 + longRetained i.

Definition longLevelA (i : Zed) :=
  308*longARun i - 379*longARise i.

Definition longLevelB (i : Zed) :=
  874*longBRise i + 1078*longBRun i.

Definition longRawX (i : Zed) :=
  longBRun i * longLevelA i + longARun i * longLevelB i.

Definition longRawY (i : Zed) :=
  longBRise i * longLevelA i - longARise i * longLevelB i.

Definition longDen (i : Zed) :=
  2 * (longARun i * longBRise i + longARise i * longBRun i).

Definition ovalA : Zed :=
  -34842526563720703125000000000.

Definition ovalB : Zed :=
  -130257568359375000000000000000.

Definition ovalC : Zed :=
  -3105468750000000000000000000000.

Definition ovalD : Zed :=
  679324645299836401367187500000000.

Definition ovalE : Zed :=
  -1971002281335449218750000000000000.

Definition ovalF : Zed :=
  -705506244956354464552591371888110387.

Definition baseX : Zed :=
  844590465733440.

Definition baseY : Zed :=
  -86394703248041.

Definition stride : Zed :=
  10000000000000000.

Definition slope (i : Zed) :=
  chooseZ (eqB i 0) 4092519351809986
   (chooseZ (eqB i 3) 4092247458297005
   (chooseZ (eqB i 4) 4092156832578926
   (chooseZ (eqB i 6) 4091975589320112
   (chooseZ (eqB i 8) 4091794356962344
   (chooseZ (eqB i 9) 4091703744870487
   (chooseZ (eqB i 12) 4091431924939423
   (chooseZ (eqB i 15) 4091160129518117
   (chooseZ (eqB i 16) 4091069536489471
   (chooseZ (eqB i 18) 4090888358597860
   (chooseZ (eqB i 20) 4090707191591675
   (chooseZ (eqB i 21) 4090616612169835
   (chooseZ (eqB i 27) 4090073192755570
   (chooseZ (eqB i 28) 4089982632369663
   (chooseZ (eqB i 30) 4089801519751836
   (chooseZ (eqB i 32) 4089620418003962
   (chooseZ (eqB i 33) 4089529871205402
   (chooseZ (eqB i 36) 4089258247107470
   (chooseZ (eqB i 39) 4088986647449391
   (chooseZ (eqB i 40) 4088896119659556
   (chooseZ (eqB i 42) 4088715072222320
   (chooseZ (eqB i 44) 4088534035639488
   (chooseZ (eqB i 45) 4088443521417631
   (chooseZ (eqB i 48) 4088171995026531
   (0)))))))))))))))))))))))).

Definition grad (i : Zed) :=
  (2*ovalA*baseX + ovalB*baseY + ovalD*trillion)*stride +
   (ovalB*baseX + 2*ovalC*baseY + ovalE*trillion)*slope i.

Definition quad (i : Zed) :=
  ovalA*stride*stride + ovalB*stride*slope i + ovalC*slope i*slope i.

Definition secondX (i : Zed) :=
  chooseZ (eqB i 24) baseX (stride*grad i - baseX*quad i).

Definition secondY (i : Zed) :=
  chooseZ (eqB i 24) baseY (slope i*grad i - baseY*quad i).

Definition secondD (i : Zed) :=
  chooseZ (eqB i 24) trillion (0-trillion*quad i).

Definition hom (a b c d e f x y z : Zed) :=
  (a*x+b*y+d*z)*x + (c*y+e*z)*y + f*z*z.

Definition disc (a b c : Zed) :=
  b*b - 4*a*c.

Definition det4 (a b c d e f : Zed) :=
  4*a*c*f + b*d*e - a*e*e - c*d*d - b*b*f.

Definition blue (x y z : Zed) :=
  hom 290 (-1623) (-245) (-198825) 274110 (-131857839) x y z.

Definition gold (x y z : Zed) :=
  hom ovalA ovalB ovalC ovalD ovalE ovalF x y z.

Definition fitsB (i : Zed) :=
  andB (ltB 0 (longDen i)) (andB (ltB 0 (secondD i))
    (andB (eqB (blue (longRawX i) (longRawY i) (longDen i)) 0)
          (eqB (gold (secondX i) (secondY i) (secondD i)) 0))).

Definition closeB (n d k : Zed) :=
  ltB (2 * absI (n-k*d)) d.

Definition printedB (s a d x z : Zed) :=
  andB (closeB (s*a) d (nearest (s*a) d))
       (closeB (s*x) z (nearest (s*a) d)).

Definition sharedB (s i : Zed) :=
  andB (printedB s (longRawX i) (longDen i) (secondX i) (secondD i))
       (printedB s (longRawY i) (longDen i) (secondY i) (secondD i)).

Definition sameSlip (s a d x z : Zed) :=
  bothI (strictRound (s*a) d (nearest (s*a) d))
        (strictRound (s*x) z (nearest (s*a) d)).

Definition shared (s i : Zed) :=
  bothI (sameSlip s (longRawX i) (longDen i) (secondX i) (secondD i))
        (sameSlip s (longRawY i) (longDen i) (secondY i) (secondD i)).

Definition incidence (i : Zed) :=
  bothI (strictI 0 (longDen i)) (bothI (strictI 0 (secondD i))
    (bothI (eqI (blue (longRawX i) (longRawY i) (longDen i)) 0)
           (eqI (gold (secondX i) (secondY i) (secondD i)) 0))).

Definition Opposite : Prop :=
  bothI (strictI 0 (disc 290 (-1623) (-245)))
   (bothI (strictI (disc ovalA ovalB ovalC) 0)
   (bothI (strictI 0 (absI (det4 290 (-1623) (-245) (-198825) 274110 (-131857839))))
          (strictI 0 (absI (det4 ovalA ovalB ovalC ovalD ovalE ovalF))))).

Theorem opposite_law : Opposite.
Proof. unfold Opposite, bothI, strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem incidence_law : eachB fitsB pooled = true.
Proof. vm_compute. reflexivity. Qed.
Theorem eleven_law : eachB (sharedB (tenPow 11)) pooled = true.
Proof. vm_compute. reflexivity. Qed.

Definition Plan (s : Ticks) := s = thirteen \/ s = seventeen \/ s = pooled.
Definition Anchors (s : Ticks) := In 0 s /\ In 12 s /\ In 24 s /\ In 36 s /\ In 48 s.
Definition Duel (s : Ticks) (n : nat) :=
  Opposite /\ forall i, In i s -> incidence i /\ shared (tenPow n) i.

Theorem clocks_law : length thirteen = 13%nat /\ length seventeen = 17%nat /\ length pooled = 25%nat.
Proof. repeat split. Qed.

Theorem anchors_law (s : Ticks) (h : Plan s) : Anchors s.
Proof.
  destruct h as [-> | [-> | ->]]; unfold Anchors;repeat split;vm_compute;tauto.
Qed.

Theorem union_law (i : Zed) : In i pooled <-> In i thirteen \/ In i seventeen.
Proof.
  cbv [pooled thirteen seventeen tickT nilT In].
  split.
  - repeat (destruct 1 as [h|h]; [subst; first [left;solve [repeat (first [left;reflexivity|right])]|right;solve [repeat (first [left;reflexivity|right])]]|revert h]);tauto.
  - intros [h|h];repeat (destruct h as [h|h]; [subst;repeat (first [left;reflexivity|right])|]);tauto.
Qed.

Theorem incidence_spec (i : Zed) : fitsB i = true <-> incidence i.
Proof.
  unfold fitsB,incidence,ltB,eqB,bothI,strictI,eqI,andB.
  repeat rewrite andb_true_iff. repeat rewrite Z.eqb_eq. repeat rewrite Z.ltb_lt. reflexivity.
Qed.

Theorem shared_spec (s i : Zed) : sharedB s i = true <-> shared s i.
Proof.
  unfold sharedB,shared,printedB,sameSlip,strictRound,closeB,ltB,andB,bothI,strictI.
  repeat rewrite andb_true_iff. repeat rewrite Z.ltb_lt. reflexivity.
Qed.

Theorem all_slips_law (n : nat) (hn : (n<12)%nat) : eachB (sharedB (tenPow n)) pooled = true.
Proof. do 12 (destruct n as [|n]; [vm_compute;reflexivity|]). lia. Qed.

Theorem rivals_law (s : Ticks) (p : Plan s) (n : nat) (hn : (n<12)%nat) : Duel s n.
Proof.
  split; [exact opposite_law|].
  intros i hi.
  assert (mem: In i pooled).
  { destruct p as [-> | [-> | ->]];try (apply union_law;tauto);exact hi. }
  pose proof incidence_law as ha. pose proof (all_slips_law n hn) as hb.
  unfold eachB in ha,hb. rewrite forallb_forall in ha,hb.
  split;[apply incidence_spec;auto|apply shared_spec;auto].
Qed.

Theorem quarters_law (j : Zed) :
    longRawX (12*j) = 144 * rawX j /\ longRawY (12*j) = 144 * rawY j /\
    longDen (12*j) = 144 * den j.
Proof.
  unfold longRawX,longRawY,longDen,longLevelA,longLevelB,longARun,longARise,longBRun,longBRise,longRetained,
    rawX,rawY,den,levelA,levelB,aRun,aRise,bRun,bRise,retained.
  repeat split;ring.
Qed.

Theorem cancel_law (g a d k : Zed) :
    reported g (trillion*(144*a)) (144*d) k <-> reported g (trillion*a) d k.
Proof.
  unfold reported,absI,weakI.
  replace (g*(trillion*(144*a))-k*(144*d)) with (144*(g*(trillion*a)-k*d)) by ring.
  rewrite Z.abs_mul. replace (Z.abs 144) with 144 by reflexivity. lia.
Qed.

Theorem nearest_law (u z : Zed) (h : 0 < z) :
    2 * absI (u - nearest u z*z) <= z.
Proof.
  assert (p : 0<2*z) by lia.
  pose proof (Z.mod_pos_bound (2*u+z) (2*z) p).
  pose proof (Z.div_mod (2*u+z) (2*z) (ltac:(lia))).
  unfold nearest,divI,absI.
  replace (2*z*((2*u+z)/(2*z))) with (2*(((2*u+z)/(2*z))*z)) in * by ring. lia.
Qed.

Theorem parent_law (s : Ticks) (p : Plan s) (i : Zed) (hi : In i s) (scale : Zed) :
    0 < longDen i /\ blue (longRawX i) (longRawY i) (longDen i) = 0 /\
    exists u v : Zed, reported scale (longRawX i) (longDen i) u /\ reported scale (longRawY i) (longDen i) v.
Proof.
  destruct (proj1 (proj2 (rivals_law s p 0%nat (ltac:(lia))) i hi)) as [pos [_ [hit _]]].
  split. exact pos. split. exact hit.
  exists (nearest (scale*longRawX i) (longDen i)),(nearest (scale*longRawY i) (longDen i)).
  split;apply nearest_law;exact pos.
Qed.
