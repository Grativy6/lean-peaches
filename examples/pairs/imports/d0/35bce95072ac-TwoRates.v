From Stdlib Require Import Arith ZArith Lia List Bool.
Require Import CellLaw DeepCells AnyRoster ModelsAndTests FullAddresses PrefixPlan.

Definition number xs b := sumOn (fun i=> if Nat.eqb (rate xs i) b then 1 else 0) xs.

Theorem frequency b xs (h:meter xs) : number xs b=number addresses b.
Proof.
  destruct (shape _ h) as [g same].
  exact (same_total _ _ _ same (fun r d=>if Nat.eqb (r+d-134) b then 1 else 0)).
Qed.
Theorem census : number addresses 0=32 /\ number addresses 13=2.
Proof. vm_compute;split;reflexivity. Qed.
Theorem twins : In 98%Z addresses /\ In 2146%Z addresses /\
   rate addresses 98%Z=13 /\ rate addresses 2146%Z=13 /\
   radius 98%Z addresses=12 /\ radius 2146%Z addresses=12.
Proof.
  assert (v:forallb (fun i=>existsb (Z.eqb i) addresses) (98%Z::2146%Z::nil)=true)
    by (vm_compute;reflexivity).
  assert (find:forall i, In i (98%Z::2146%Z::nil) -> In i addresses).
  { rewrite forallb_forall in v. intros i m;specialize (v i m);apply existsb_exists in v as [j [h e]].
    apply Z.eqb_eq in e;now rewrite e. }
  split;[apply find;left;reflexivity|split;[apply find;right;left;reflexivity|]].
  vm_compute;repeat split.
Qed.

Theorem at_seven d : total d<=351 <-> 7<=d.
Proof. destruct d as [|[|[|[|[|[|[|d]]]]]]];cbn [total];lia. Qed.
Lemma flat m B (late:13<=B) :
    supported 137 addresses (fun _=>m) B <-> 13<=m.
Proof.
  rewrite (FullAddresses.exact _ _ _ complete late). split.
  - intro h;specialize (h 98%Z (proj1 twins)).
    rewrite (proj1 (proj2 (proj2 twins))) in h;assumption.
  - intros h i x;exact (Nat.le_trans _ _ _ (ceiling _ complete i x) h).
Qed.
