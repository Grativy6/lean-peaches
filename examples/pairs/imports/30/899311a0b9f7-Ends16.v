From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps JoinPrefix EighteenRows SortedGap.
Local Open Scope nat_scope.
Require Import OddPositions PolynomialRows SplitRows.
Local Open Scope Z_scope.

Definition roots : list Z := [
   14615061385391066045185059040423345483491891020374736912;
   210493022538091641865736658248039797050395432306461376545;
   107802497312641580891128514242708998399820993904779953218;
   171369204321242688289452194846478188466058674731889663107;
   385110142374736496265430434542635139145664871808739195140;
   191325198254184918574592133121698000493012616542843206149;
   162592785939866761879536388231197740659008920569795236870;
   188932336168165125612965580784682778466979976181719427079;
   15124802117593667722375838647302635206678159791381925896;
   2126365322759971866530194035950874815817961457581285385;
   47956707109531078414723505161939853213181721014564470794;
   149503619372634719984070947014511416132272380060554330123;
   261247957724791742794947000666720697665081969006955134988;
   21184001588520696716298742082427506547134987472230809613;
   94023686903331155099465777616442884240076316731321876494;
   330505762336521974415982065419715050053706419072820314127].
Fixpoint distinctZ (xs:list Z) := match xs with
 | []=>true
 | x::l=>negb (existsb (Z.eqb x) l) && distinctZ l end.
Lemma sound xs : distinctZ xs=true -> NoDup xs.
Proof.
  induction xs as [|x l IH];[constructor|].
  cbn [distinctZ]. rewrite andb_true_iff,negb_true_iff. intros [a b].
  constructor;[intro m;apply not_true_iff_false in a;apply a,existsb_exists;
    exists x;split;[easy|apply Z.eqb_refl]|auto].
Qed.

Lemma separate : NoDup roots.
Proof. apply sound;vm_compute;reflexivity. Qed.
Lemma initial : forall z,In z roots -> (bits 199|poly 16 z).
Proof. exact (test_ok 16 167 roots ltac:(vm_compute;reflexivity)). Qed.
Lemma loss z : In z roots -> (cost z roots<=11)%nat.
Proof.
  assert (T:forallb (fun i=>Nat.leb (cost i roots) 11) roots=true) by (vm_compute;reflexivity).
  intro m;apply Nat.leb_le;exact (proj1 (forallb_forall _ _) T z m).
Qed.

Definition value (n:nat) := Z.of_nat (R.ways n 16).
Definition zeroAt n d := (bits d|value n).

Theorem binary n d (h:(d<=184)%nat) (dv:zeroAt n d) :
    exists x,In x roots /\ (bits (4+d)|x-Z.of_nat n).
Proof.
  set (q:=bits (4+d)).
  destruct (existsb (fun z=>(z-Z.of_nat n) mod q=?0) roots) eqn:E.
  - apply existsb_exists in E. destruct E as [x [m u]].
    exists x;split;[exact m|apply Z.mod_divide;[apply nonzero|apply Z.eqb_eq;easy]].
  - exfalso.
    apply (split_rows false 0 1 (4+d) 16 (d+15) roots (Z.of_nat n)).
    + discriminate.
    + exact separate.
    + reflexivity.
    + vm_compute;reflexivity.
    + intros z m;apply (lower (d+15) 199 _ ltac:(lia) (initial z m)).
    + intros z m;pose proof (loss _ m);lia.
    + intros z m U;apply not_true_iff_false in E;apply E,existsb_exists;exists z;split;[easy|].
      apply Z.eqb_eq,Z.mod_divide;[unfold q;apply nonzero|exact U].
    + rewrite concat,poly_eq. destruct dv as [y eq]. unfold value in eq. rewrite eq.
      assert (fact 16=638512875*bits 15) by reflexivity.
      rewrite H;exists (638512875*y);ring.
Qed.
