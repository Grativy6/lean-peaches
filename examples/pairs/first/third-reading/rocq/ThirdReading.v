From Stdlib Require Import ZArith Lia Bool List.
Require MoreChecks TwoSlips SevenDesk CutPairs SignedSites Cases7 SharedFault Report7.
Open Scope nat_scope.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition given (p q:Prop) := p -> q.
Definition iffP (p q:Prop) := p <-> q.
Definition deny (p:Prop) := ~p.
Definition allN (p:nat->Prop) := forall i,p i.
Definition allB (p:bool->Prop) := forall i,p i.
Definition allZ (p:Z->Prop) := forall i,p i.
Definition allE (p:Report7.example->Prop) := forall i,p i.
Definition allR (p:SevenDesk.row->Prop) := forall i,p i.
Definition allC (p:CutPairs.cuts->Prop) := forall i,p i.
Definition allS (p:SevenDesk.site->Prop) := forall i,p i.
Definition eqR := SevenDesk.same.
Definition leN (x y:nat) := x<=y.
Definition eqN (x y:nat) := x=y.
Definition ltN (x y:nat) := x<y.
Definition eqB (x y:bool) := x=y.
Definition eqZ (x y:Z) := x=y.
Definition ltZ (x y:Z) := (x<y)%Z.
Definition leZ (x y:Z) := (x<=y)%Z.
Definition negZ := Z.opp.
Definition plus := Z.add.
Definition natZ := Z.of_nat.
Definition times := Nat.mul.
Definition porch := false.
Definition dust := true.
Definition raw := Cases7.received.
Definition row := SevenDesk.packet.
Definition fromTeam := Cases7.rival.
Definition tie := Cases7.equalQ.
Definition answer := Cases7.answer.
Definition agrees := Cases7.agreementAt.
Definition possible := SevenDesk.possible.
Definition scaled := TwoSlips.Packet.
Definition survives := Report7.survives.
Definition sent := Report7.actual.
Definition arrived := Report7.admits.
Definition realShape := CutPairs.realized.
Definition enough := SharedFault.enough.
Definition repeated (k n:nat) := SharedFault.succeeds k n (SharedFault.repeatBit n).
Definition protocol := SevenDesk.protocol.
Definition check := SevenDesk.read.
Definition mark := SevenDesk.mark.
Definition direct := CutPairs.direct.
Definition shape := CutPairs.shape.
Definition rivalA i j := CutPairs.shape (CutPairs.porch i j).
Definition rivalB i j := CutPairs.shape (CutPairs.dust i j).
Definition damaged := CutPairs.raw.
Definition safe := Report7.allShapes.
Definition protects := CutPairs.protects.
Definition distinct := SevenDesk.apart.
Definition good := SignedSites.good.
Definition mass := SignedSites.mass.
Definition eqS (i j:SevenDesk.site) := i=j.
Definition allLists (p:list SevenDesk.row->Prop) := forall gs,p gs.
Definition smallTests := MoreChecks.tinyTest.
Definition covers := MoreChecks.protectsAll.
Definition separates := MoreChecks.separates.
Definition six := MoreChecks.six.
Definition three := MoreChecks.three.
Definition two := MoreChecks.two.
Definition one := MoreChecks.one.

Definition FiguresLaw : Prop :=
  both (eqR (fromTeam porch) (row 24 64 17 54 7 47 71))
    (both (eqR (fromTeam dust) (row 22 64 17 54 7 47 73))
    (both (eqR tie (row 24 62 17 52 7 45 69))
    (both (eqZ (answer porch (fromTeam porch)) 797)
    (both (eqZ (answer dust (fromTeam dust)) 797)
    (both (eqZ (answer dust (fromTeam porch)) 783)
    (both (eqZ (answer porch tie) 765) (eqZ (answer dust tie) 765)))))))
.

Definition ExamplesLaw : Prop :=
  allE (fun e => allB (fun b => realShape (sent e b)))
.

Definition KnownLaw : Prop :=
  allR (fun x => allZ (fun q => allB (fun b => allR (fun y => allR (fun z =>
    given (possible x q b y) (given (possible x q b z) (eqR y z)))))))
.

Definition RivalLaw : Prop :=
  allB (fun b => allR (fun y => iffP (possible raw 797 b y) (eqR y (fromTeam b))))
.

Definition FractionLaw : Prop :=
  allB (fun b => allN (fun d => allN (fun j => allN (fun a =>
    given (ltN 0 d) (iffP (scaled b d j a)
      (either (both (eqB b porch) (both (eqN j 0) (eqN a (times 24 d))))
        (both (eqB b dust) (both (eqN j 6) (eqN a (times 73 d))))))))))
.

Definition CutoffLaw : Prop :=
  allZ (fun k => iffP (agrees k) (either (ltZ k 22) (leZ 24 k)))
.

Definition OriginalLaw : Prop :=
  both (deny (agrees 23)) (agrees 24)
.

Definition PrefixLaw : Prop :=
  allE (fun e => allN (fun n => allB (fun b => allR (fun y => given (leN n 3)
    (iffP (arrived e n b y) (both (survives e n b) (eqR y (sent e b))))))))
.

Definition RepeatLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 1 k) (given (leN k n) (repeated k n))))
.

Definition BitsLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 1 k) (given (leN k 3)
    (iffP (enough k n) (leN k n)))))
.

Definition AxesLaw : Prop :=
  allC (fun t => allZ (fun a => allZ (fun b => allZ (fun c => allZ (fun d =>
    given (eqZ (plus (plus (plus a b) c) d) 0)
    (eqZ (check (mark a b c d) (shape t)) (direct t a b c d)))))))
.

Definition PairsLaw : Prop :=
  allS (fun i => allS (fun j =>
    both (realShape (rivalA i j)) (both (realShape (rivalB i j))
    (both (possible (damaged i j) (answer porch (rivalA i j)) porch (rivalA i j))
    (both (possible (damaged i j) (answer porch (rivalA i j)) dust (rivalB i j))
    (both (given (eqR (rivalA i j) (rivalB i j)) (eqS i j))
      (allR (fun g => iffP (eqZ (check g (rivalA i j)) (check g (rivalB i j)))
        (eqZ (g i) (g j))))))))))
.

Definition BenchLaw : Prop :=
  allR (fun g => iffP (safe g) (protects g))
.

Definition ColumnsLaw : Prop :=
  allR (fun g => iffP (protects g) (distinct g))
.

Definition SignsLaw : Prop :=
  allZ (fun a => allZ (fun b => allZ (fun c => allZ (fun d =>
    given (eqZ (plus (plus (plus a b) c) d) 0)
    (iffP (protects (mark a b c d)) (good a b (negZ c) (negZ d)))))))
.

Definition CostLaw : Prop :=
  allZ (fun a => allZ (fun b => allZ (fun c => allZ (fun d =>
    given (eqZ (plus (plus (plus a b) c) d) 0)
    (given (protects (mark a b c d)) (leN 8 (mass a b c d)))))))
.

Definition PossibleLaw : Prop :=
  both (protects (mark 1 (negZ 2) (negZ 2) 3)) (eqN (mass 1 (negZ 2) (negZ 2) 3) 8)
.

Definition KeyLaw : Prop :=
  both (eqZ (check (mark 1 (negZ 2) (negZ 2) 3) (fromTeam porch)) 233)
    (eqZ (check (mark 1 (negZ 2) (negZ 2) 3) (fromTeam dust)) 229)
.

Definition ExistingLaw : Prop :=
  allB (fun b => distinct (protocol b))
.

Definition SmallLaw : Prop :=
  allLists (fun gs => given (smallTests gs) (separates gs))
.

Definition PanelLaw : Prop :=
  allLists (fun gs => iffP (covers gs) (separates gs))
.

Definition ChoicesLaw : Prop :=
  both (covers six) (both (covers three) (both (covers two) (covers one)))
.

Theorem figures_law : FiguresLaw.
Proof.
  exact Cases7.figures.
Qed.

Theorem examples_law : ExamplesLaw.
Proof.
  exact Report7.real.
Qed.

Theorem known_law : KnownLaw.
Proof.
  exact SevenDesk.unique.
Qed.

Theorem rival_law : RivalLaw.
Proof.
  exact Cases7.exactly.
Qed.

Theorem fraction_law : FractionLaw.
Proof.
  exact TwoSlips.repair_law.
Qed.

Theorem cutoff_law : CutoffLaw.
Proof.
  exact Cases7.cutoff.
Qed.

Theorem original_law : OriginalLaw.
Proof.
  unfold OriginalLaw,both,deny,agrees. rewrite !Cases7.cutoff. lia.
Qed.

Theorem prefix_law : PrefixLaw.
Proof.
  exact Report7.matrix.
Qed.

Theorem repeat_law : RepeatLaw.
Proof.
  exact SharedFault.repeated.
Qed.

Theorem bits_law : BitsLaw.
Proof.
  exact SharedFault.price.
Qed.

Theorem axes_law : AxesLaw.
Proof.
  exact CutPairs.physical.
Qed.

Theorem pairs_law : PairsLaw.
Proof.
  exact CutPairs.rivals.
Qed.

Theorem bench_law : BenchLaw.
Proof.
  exact Report7.test.
Qed.

Theorem columns_law : ColumnsLaw.
Proof.
  exact CutPairs.exactly.
Qed.

Theorem signs_law : SignsLaw.
Proof.
  exact SignedSites.rule.
Qed.

Theorem cost_law : CostLaw.
Proof.
  exact SignedSites.lower.
Qed.

Theorem possible_law : PossibleLaw.
Proof.
  exact SignedSites.new_plan.
Qed.

Theorem key_law : KeyLaw.
Proof.
  exact Report7.key.
Qed.

Theorem existing_law : ExistingLaw.
Proof.
  exact SevenDesk.designs.
Qed.

Theorem small_law : SmallLaw.
Proof.
  exact MoreChecks.necessary.
Qed.

Theorem panel_law : PanelLaw.
Proof.
  exact MoreChecks.price.
Qed.

Theorem choices_law : ChoicesLaw.
Proof.
  exact MoreChecks.examples.
Qed.
