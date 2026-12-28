From Stdlib Require Import ZArith Lia List Bool.
Require Import Guard Reports Precision TwoDials OneEllipse.
Open Scope Z_scope.
Definition memberB (u : Zed) (s : Ticks) := existsb (Z.eqb u) s.
Definition orB (p q : bool) := orb p q.

Definition grid : Ticks :=
  tickT 0 (tickT 1 (tickT 2 (tickT 3 (tickT 4 (tickT 5 (tickT 6 (tickT 7 (tickT 8 (tickT 9 (tickT 10 (tickT 11 (tickT 12 (tickT 13 (tickT 14 (tickT 15 (tickT 16 (tickT 17 (tickT 18 (tickT 19 (tickT 20 (tickT 21 (tickT 22 (tickT 23 (tickT 24 (tickT 25 (tickT 26 (tickT 27 (tickT 28 (tickT 29 (tickT 30 (tickT 31 (tickT 32 (tickT 33 (tickT 34 (tickT 35 (tickT 36 (tickT 37 (tickT 38 (tickT 39 (tickT 40 (tickT 41 (tickT 42 (tickT 43 (tickT 44 (tickT 45 (tickT 46 (tickT 47 (tickT 48 (nilT))))))))))))))))))))))))))))))))))))))))))))))))).

Definition miss : Ticks :=
  tickT 17 (tickT 19 (tickT 46 (tickT 47 (nilT)))).

Definition remain : Ticks :=
  tickT 0 (tickT 1 (tickT 2 (tickT 3 (tickT 4 (tickT 5 (tickT 6 (tickT 7 (tickT 8 (tickT 9 (tickT 10 (tickT 11 (tickT 12 (tickT 13 (tickT 14 (tickT 15 (tickT 16 (tickT 18 (tickT 20 (tickT 21 (tickT 22 (tickT 23 (tickT 24 (tickT 25 (tickT 26 (tickT 27 (tickT 28 (tickT 29 (tickT 30 (tickT 31 (tickT 32 (tickT 33 (tickT 34 (tickT 35 (tickT 36 (tickT 37 (tickT 38 (tickT 39 (tickT 40 (tickT 41 (tickT 42 (tickT 43 (tickT 44 (tickT 45 (tickT 48 (nilT))))))))))))))))))))))))))))))))))))))))))))).

Definition eitherB (i : Zed) :=
  orB (memberB i miss) (memberB i remain).

Definition nextA : Zed :=
  -950606759562500000000000000000000.

Definition nextB : Zed :=
  -26128187500000000000000000000000000.

Definition nextC : Zed :=
  -302375000000000000000000000000000000.

Definition nextD : Zed :=
  64036831773708408750000000000000000000.

Definition nextE : Zed :=
  -188328643681875000000000000000000000000.

Definition nextF : Zed :=
  -69326980413825972810059832129835615514887.

Definition lineScale : Zed :=
  10000000000000000000.

Definition anchorX : Zed :=
  844590465733444.

Definition anchorY : Zed :=
  -86394703248038.

Definition oldStep (i : Zed) :=
  chooseZ (eqB i 0) 4092519351809986842
   (chooseZ (eqB i 1) 4092428717912245940
   (chooseZ (eqB i 2) 4092338086741371444
   (chooseZ (eqB i 3) 4092247458297004299
   (chooseZ (eqB i 4) 4092156832578925332
   (chooseZ (eqB i 5) 4092066209586719680
   (chooseZ (eqB i 6) 4091975589320112360
   (chooseZ (eqB i 7) 4091884971778744568
   (chooseZ (eqB i 8) 4091794356962341436
   (chooseZ (eqB i 9) 4091703744870488377
   (chooseZ (eqB i 10) 4091613135502966553
   (chooseZ (eqB i 11) 4091522528859361512
   (chooseZ (eqB i 12) 4091431924939426573
   (chooseZ (eqB i 13) 4091341323742775368
   (chooseZ (eqB i 14) 4091250725269105441
   (chooseZ (eqB i 15) 4091160129518114390
   (chooseZ (eqB i 16) 4091069536489471932
   (chooseZ (eqB i 18) 4090888358597856096
   (chooseZ (eqB i 20) 4090707191591672818
   (chooseZ (eqB i 21) 4090616612169821283
   (chooseZ (eqB i 22) 4090526035468365899
   (chooseZ (eqB i 23) 4090435461486976820
   (chooseZ (eqB i 25) 4090254321683078519
   (chooseZ (eqB i 26) 4090163755859937847
   (chooseZ (eqB i 27) 4090073192755572655
   (chooseZ (eqB i 28) 4089982632369653411
   (chooseZ (eqB i 29) 4089892074701850646
   (chooseZ (eqB i 30) 4089801519751834955
   (chooseZ (eqB i 31) 4089710967519332822
   (chooseZ (eqB i 32) 4089620418003959137
   (chooseZ (eqB i 33) 4089529871205412595
   (chooseZ (eqB i 34) 4089439327123364038
   (chooseZ (eqB i 35) 4089348785757484375
   (chooseZ (eqB i 36) 4089258247107472480
   (chooseZ (eqB i 37) 4089167711172999380
   (chooseZ (eqB i 38) 4089077177953736168
   (chooseZ (eqB i 39) 4088986647449381897
   (chooseZ (eqB i 40) 4088896119659551990
   (chooseZ (eqB i 41) 4088805594583973521
   (chooseZ (eqB i 42) 4088715072222317832
   (chooseZ (eqB i 43) 4088624552574256326
   (chooseZ (eqB i 44) 4088534035639488359
   (chooseZ (eqB i 45) 4088443521417629682
   (chooseZ (eqB i 48) 4088171995026532398
   (0)))))))))))))))))))))))))))))))))))))))))))).

Definition oldDot (i : Zed) :=
  (2*ovalA*baseX + ovalB*baseY + ovalD*trillion)*lineScale +
   (ovalB*baseX + 2*ovalC*baseY + ovalE*trillion)*oldStep i.

Definition oldQuad (i : Zed) :=
  ovalA*lineScale*lineScale + ovalB*lineScale*oldStep i + ovalC*oldStep i*oldStep i.

Definition oldX (i : Zed) :=
  chooseZ (eqB i 24) baseX (lineScale*oldDot i - baseX*oldQuad i).

Definition oldY (i : Zed) :=
  chooseZ (eqB i 24) baseY (oldStep i*oldDot i - baseY*oldQuad i).

Definition oldD (i : Zed) :=
  chooseZ (eqB i 24) trillion (0-trillion*oldQuad i).

Definition newStep (i : Zed) :=
  chooseZ (eqB i 0) 4092519351843373232
   (chooseZ (eqB i 1) 4092428717943074500
   (chooseZ (eqB i 2) 4092338086769582029
   (chooseZ (eqB i 3) 4092247458322547983
   (chooseZ (eqB i 4) 4092156832601764403
   (chooseZ (eqB i 5) 4092066209606827642
   (chooseZ (eqB i 6) 4091975589337473928
   (chooseZ (eqB i 7) 4091884971793355669
   (chooseZ (eqB i 8) 4091794356974209205
   (chooseZ (eqB i 9) 4091703744879631158
   (chooseZ (eqB i 10) 4091613135509413894
   (chooseZ (eqB i 11) 4091522528863154165
   (chooseZ (eqB i 12) 4091431924940616492
   (chooseZ (eqB i 13) 4091341323741425709
   (chooseZ (eqB i 14) 4091250725265290557
   (chooseZ (eqB i 15) 4091160129511919831
   (chooseZ (eqB i 16) 4091069536480994443
   (chooseZ (eqB i 17) 4090978946172139488
   (chooseZ (eqB i 18) 4090888358585147757
   (chooseZ (eqB i 19) 4090797773719588598
   (chooseZ (eqB i 20) 4090707191575254910
   (chooseZ (eqB i 21) 4090616612151772041
   (chooseZ (eqB i 22) 4090526035448849203
   (chooseZ (eqB i 23) 4090435461466167733
   (chooseZ (eqB i 25) 4090254321660254564
   (chooseZ (eqB i 26) 4090163755836413772
   (chooseZ (eqB i 27) 4090073192731568239
   (chooseZ (eqB i 28) 4089982632345399606
   (chooseZ (eqB i 29) 4089892074677589579
   (chooseZ (eqB i 30) 4089801519727819922
   (chooseZ (eqB i 31) 4089710967495828289
   (chooseZ (eqB i 32) 4089620417981240738
   (chooseZ (eqB i 33) 4089529871183756823
   (chooseZ (eqB i 34) 4089439327103099566
   (chooseZ (eqB i 35) 4089348785738889827
   (chooseZ (eqB i 36) 4089258247090878239
   (chooseZ (eqB i 37) 4089167711158736893
   (chooseZ (eqB i 38) 4089077177942148038
   (chooseZ (eqB i 39) 4088986647440832464
   (chooseZ (eqB i 40) 4088896119654389743
   (chooseZ (eqB i 41) 4088805594582575624
   (chooseZ (eqB i 42) 4088715072225076240
   (chooseZ (eqB i 43) 4088624552581569403
   (chooseZ (eqB i 44) 4088534035651765614
   (chooseZ (eqB i 45) 4088443521435291771
   (chooseZ (eqB i 46) 4088353009931886386
   (chooseZ (eqB i 47) 4088262501141232253
   (chooseZ (eqB i 48) 4088171995062984346
   (0)))))))))))))))))))))))))))))))))))))))))))))))).

Definition newDot (i : Zed) :=
  (2*nextA*anchorX + nextB*anchorY + nextD*trillion)*lineScale +
   (nextB*anchorX + 2*nextC*anchorY + nextE*trillion)*newStep i.

Definition newQuad (i : Zed) :=
  nextA*lineScale*lineScale + nextB*lineScale*newStep i + nextC*newStep i*newStep i.

Definition newX (i : Zed) :=
  chooseZ (eqB i 24) anchorX (lineScale*newDot i - anchorX*newQuad i).

Definition newY (i : Zed) :=
  chooseZ (eqB i 24) anchorY (newStep i*newDot i - anchorY*newQuad i).

Definition newD (i : Zed) :=
  chooseZ (eqB i 24) trillion (0-trillion*newQuad i).

Definition replacement (x y z : Zed) :=
  hom nextA nextB nextC nextD nextE nextF x y z.

Definition secondB (i : Zed) :=
  andB (ltB 0 (longDen i)) (andB (ltB 0 (newD i))
   (andB (eqB (blue (longRawX i) (longRawY i) (longDen i)) 0)
         (eqB (replacement (newX i) (newY i) (newD i)) 0))).

Definition laterB (s i : Zed) :=
  andB (printedB s (longRawX i) (longDen i) (newX i) (newD i))
       (printedB s (longRawY i) (longDen i) (newY i) (newD i)).

Definition later (s i : Zed) :=
  bothI (sameSlip s (longRawX i) (longDen i) (newX i) (newD i))
        (sameSlip s (longRawY i) (longDen i) (newY i) (newD i)).

Definition aligned (i : Zed) :=
  bothI (strictI 0 (longDen i)) (bothI (strictI 0 (newD i))
    (bothI (eqI (blue (longRawX i) (longRawY i) (longDen i)) 0)
           (eqI (replacement (newX i) (newY i) (newD i)) 0))).

Definition newProper : Prop :=
  bothI (strictI (disc nextA nextB nextC) 0)
    (strictI 0 (absI (det4 nextA nextB nextC nextD nextE nextF))).

Definition coarse : Zed :=
  100000000000.

Definition denom : Zed :=
  2*coarse.

Definition earlierB (i : Zed) :=
  andB (ltB 0 (oldD i)) (andB (eqB (gold (oldX i) (oldY i) (oldD i)) 0)
   (andB (printedB coarse (longRawX i) (longDen i) (oldX i) (oldD i))
         (printedB coarse (longRawY i) (longDen i) (oldY i) (oldD i)))).

Definition earlier (i : Zed) :=
  bothI (strictI 0 (oldD i)) (bothI (eqI (gold (oldX i) (oldY i) (oldD i)) 0)
   (bothI (sameSlip coarse (longRawX i) (longDen i) (oldX i) (oldD i))
          (sameSlip coarse (longRawY i) (longDen i) (oldY i) (oldD i)))).

Definition highX (i : Zed) :=
  2*nearest (coarse*longRawX i) (longDen i) + 1.

Definition lowY (i : Zed) :=
  2*nearest (coarse*longRawY i) (longDen i) - 1.

Definition lowerGX (i : Zed) :=
  2*ovalA*highX i + ovalB*(lowY i+2) + ovalD*denom.

Definition upperGY (i : Zed) :=
  2*ovalC*lowY i + ovalB*highX i + ovalE*denom.

Definition barredB (i : Zed) :=
  andB (ltB (gold (highX i) (lowY i) denom) 0)
   (andB (ltB 0 (lowerGX i)) (ltB (upperGY i) 0)).

Definition barred (i : Zed) :=
  bothI (strictI (gold (highX i) (lowY i) denom) 0)
   (bothI (strictI 0 (lowerGX i)) (strictI (upperGY i) 0)).

Theorem proper_law : newProper.
Proof. unfold newProper,bothI,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem split_law : eachB eitherB grid = true.
Proof. vm_compute. reflexivity. Qed.
Theorem barred_law : eachB barredB miss = true.
Proof. vm_compute. reflexivity. Qed.
Theorem prior_law : eachB earlierB remain = true.
Proof. vm_compute. reflexivity. Qed.
Theorem incidence_law : eachB secondB grid = true.
Proof. vm_compute. reflexivity. Qed.
Theorem eleven_law : eachB (laterB (tenPow 11%nat)) grid = true.
Proof. vm_compute. reflexivity. Qed.

Theorem layout_law : length grid=49%nat /\ length remain=45%nat /\ length miss=4%nat /\ Anchors grid.
Proof. unfold Anchors. repeat split; vm_compute;tauto. Qed.

Theorem cover_law (i : Zed) (h:In i grid) : In i miss \/ In i remain.
Proof.
  pose proof split_law as hv. unfold eachB in hv. rewrite forallb_forall in hv. specialize (hv i h).
  unfold eitherB,orB,memberB in hv. rewrite orb_true_iff in hv.
  destruct hv as [hv|hv];apply existsb_exists in hv;destruct hv as [j [in0 eq]];
    apply Z.eqb_eq in eq;subst j;auto.
Qed.

Theorem bound_spec (i : Zed) (h:In i miss) : barred i.
Proof.
  pose proof barred_law as hv. unfold eachB in hv. rewrite forallb_forall in hv. specialize (hv i h).
  unfold barredB,andB,ltB in hv. repeat rewrite andb_true_iff in hv.
  repeat rewrite Z.ltb_lt in hv. exact hv.
Qed.

Theorem prior_spec (i : Zed) (h:In i remain) : earlier i.
Proof.
  pose proof prior_law as hv. unfold eachB in hv. rewrite forallb_forall in hv. specialize (hv i h).
  unfold earlierB,printedB,closeB,andB,ltB,eqB in hv. repeat rewrite andb_true_iff in hv.
  repeat rewrite Z.ltb_lt in hv. repeat rewrite Z.eqb_eq in hv. exact hv.
Qed.

Theorem incidence_spec (i : Zed) (h:In i grid) : aligned i.
Proof.
  pose proof incidence_law as hv. unfold eachB in hv. rewrite forallb_forall in hv. specialize (hv i h).
  unfold secondB,andB,ltB,eqB in hv. repeat rewrite andb_true_iff in hv.
  repeat rewrite Z.ltb_lt in hv. repeat rewrite Z.eqb_eq in hv. exact hv.
Qed.

Theorem all_slips_law (n:nat) (hn:(n<12)%nat) : eachB (laterB (tenPow n)) grid = true.
Proof. do 12 (destruct n as [|n]; [vm_compute;reflexivity|]). lia. Qed.

Theorem duel_law (n:nat) (hn:(n<12)%nat) :
    Opposite /\ newProper /\ forall i, In i grid -> aligned i /\ later (tenPow n) i.
Proof.
  split. exact opposite_law. split. exact proper_law.
  intros i h. split. exact (incidence_spec i h).
  pose proof (all_slips_law n hn) as hv. unfold eachB in hv. rewrite forallb_forall in hv. specialize (hv i h).
  unfold laterB,printedB,closeB,andB,ltB in hv. repeat rewrite andb_true_iff in hv.
  repeat rewrite Z.ltb_lt in hv. exact hv.
Qed.

Theorem report_law (i : Zed) (h:In i grid) :
    0 < longDen i /\ strictRound (coarse * longRawX i) (longDen i)
      (nearest (coarse*longRawX i) (longDen i)) /\
      strictRound (coarse * longRawY i) (longDen i) (nearest (coarse*longRawY i) (longDen i)).
Proof.
  destruct (proj2 (proj2 (duel_law 11%nat (ltac:(lia)))) i h) as [[ha _] [[hb _] [hc _]]].
  exact (conj ha (conj hb hc)).
Qed.
