From Stdlib Require Import ZArith Lia.
Require Import OldFineGrid.
Open Scope Z_scope.
Definition Plan := Z->bool.
Definition Clean (p:Plan) := forall i j:Z, Conflict i j -> p i=true -> p j=true -> False.
Definition Nail (k:Z) :=
  k=(1688103492) \/
  k=(-173230345) \/
  k=(1688120942) \/
  k=(-173223200) \/
  k=(1688163849) \/
  k=(-173205632) \/
  k=(1688170209) \/
  k=(-173203028) \/
  k=(1688179031) \/
  k=(-173199416) \/
  k=(1689405784) \/
  k=(-172697444) \/
  k=(1690054737) \/
  k=(-172432140).
Definition ShowCut (p:Plan) (k:Z) := p k=true \/ ~Nail k.

Theorem visible_dec (p:Plan) (k:Z) : {ShowCut p k}+{~ShowCut p k}.
Proof.
  assert (t:{Nail k}+{~Nail k}).
  { unfold Nail. destruct (Z.eq_dec k (1688103492)) as [e0|e0]; [left;tauto|].
    destruct (Z.eq_dec k (-173230345)) as [e1|e1]; [left;tauto|].
    destruct (Z.eq_dec k (1688120942)) as [e2|e2]; [left;tauto|].
    destruct (Z.eq_dec k (-173223200)) as [e3|e3]; [left;tauto|].
    destruct (Z.eq_dec k (1688163849)) as [e4|e4]; [left;tauto|].
    destruct (Z.eq_dec k (-173205632)) as [e5|e5]; [left;tauto|].
    destruct (Z.eq_dec k (1688170209)) as [e6|e6]; [left;tauto|].
    destruct (Z.eq_dec k (-173203028)) as [e7|e7]; [left;tauto|].
    destruct (Z.eq_dec k (1688179031)) as [e8|e8]; [left;tauto|].
    destruct (Z.eq_dec k (-173199416)) as [e9|e9]; [left;tauto|].
    destruct (Z.eq_dec k (1689405784)) as [e10|e10]; [left;tauto|].
    destruct (Z.eq_dec k (-172697444)) as [e11|e11]; [left;tauto|].
    destruct (Z.eq_dec k (1690054737)) as [e12|e12]; [left;tauto|].
    destruct (Z.eq_dec k (-172432140)) as [e13|e13]; [left;tauto|].
    right. tauto. }
  unfold ShowCut. destruct (p k),t. all:try (left;tauto).
  right. intuition discriminate.
Qed.

Theorem adjacent_law (p:Plan) (j:Z) : ShowCut p j \/ ShowCut p (j+1).
Proof.
  destruct (visible_dec p j). left;assumption.
  right. right. unfold ShowCut,Nail in *. lia.
Qed.

Theorem allowed_law {p:Plan} (ok:Clean p) {i j:Z} (a:ShowCut p i) (b:ShowCut p j):~Conflict i j.
Proof.
  intro h. assert (pair:Nail i /\ Nail j) by (unfold Nail;unfold Conflict in h;lia).
  unfold ShowCut in *. apply (ok i j h);tauto.
Qed.

Theorem clear_law (p:Plan) (i:Z) (h:i=1689000000 \/ i=1688000000 \/ i=1692000000 \/ i=(-174000000) \/ i=(-172000000)) :
    ShowCut p i.
Proof. right. unfold Nail. lia. Qed.
