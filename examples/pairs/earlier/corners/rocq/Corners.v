From Stdlib Require Import Arith Bool.
Require Import Verdict Work Shape Price Pairing.
Definition allN (p:nat->Prop) := forall n,p n.
Definition allB (p:bool->Prop) := forall b,p b.
Definition allS (_:nat) (p:Log->Prop) := forall s,p s.
Definition allR (p:Ballots->Prop) := forall r,p r.
Definition allG (p:Gate->Prop) := forall g,p g.
Definition allP (p:(bool->Prop)->Prop) := forall u,p u.
Definition allQ (p:(bool->bool->bool->bool)->Prop) := forall q,p q.
Definition implies (a b:Prop) := a->b.
Definition both (a b:Prop) := a /\ b.
Definition either (a b:Prop) := a \/ b.
Definition iffP (a b:Prop) := a<->b.
Definition deny (a:Prop) := ~a.
Definition ltN (a b:nat) := a<b.
Definition leN (a b:nat) := a<=b.
Definition eqB (a b:bool) := a=b.
Definition next := S.
Definition known := KnowBoth.
Definition real := Coherent.
Definition failures n s := total n (no s).
Definition covered := Covered.
Definition openWork := Both.
Definition cost := remaining.
Definition work := Can.
Definition resolved := After.
Definition waiting := Before.
Definition clash g := exists x,row g x.
Definition diag := Pairing.diagonal.
Definition lonely := Pairing.single.
Definition pair := Pairing.profile.
Definition everyWorker := Pairing.allWorkers.
Definition hidden := Pairing.hidden.
Definition switch := Pairing.switch.
Definition skill := andb.
Definition solves := Pairing.one.
Definition ordinary := Before square 2 0 0 empty.

Definition PublicLaw : Prop :=
allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allR (fun r =>
  iffP (known n a b s r)
    (both (real n a b s) (both (either (ltN a (failures n s)) (covered n b s)) (SettlesVote r))))))))
.
Definition WorkLaw : Prop :=
allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allN (fun k =>
  iffP (work n a b s k) (implies (openWork n a b s) (leN (cost n a b s) k)))))))
.
Definition ProjectionLaw : Prop :=
allG (fun g => allP (fun u => allP (fun v =>
  implies (keeps g u v)
  (iffP (zero (allows g)) (both (flat u) (flat v))))))
.
Definition RowLaw : Prop :=
allG (fun g =>
  implies (wide g)
  (implies (fork g)
  (clash g)))
.
Definition FixedLaw : Prop :=
allG (fun g => allB (fun e => allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allN (fun k =>
  iffP (resolved g e n a b s k) (implies (col g e) (work n a b s k)))))))))
.
Definition DiagonalLaw : Prop :=
allG (fun g => allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allN (fun k =>
  implies (wide g)
  (implies (openWork n a b s)
  (implies (deny (fork g))
  (iffP (waiting g n a b s k) (leN 1 k))))))))))
.
Definition ControlLaw : Prop :=
allG (fun g => allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allN (fun k =>
  implies (wide g)
  (implies (fork g)
  (iffP (waiting g n a b s (next k)) (work n a b s k)))))))))
.
Definition PriceLaw : Prop :=
allG (fun g => allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allN (fun k =>
  implies (wide g)
  (implies (openWork n a b s)
  (implies (fork g)
  (iffP (waiting g n a b s k) (leN (next (cost n a b s)) k))))))))))
.
Definition SingletonLaw : Prop :=
zero (allows lonely)
.
Definition MirrorLaw : Prop :=
both (wide diag)
    (both (deny (fork diag))
    (deny (zero (allows diag))))
.
Definition WorkersLaw : Prop :=
everyWorker
.
Definition ProfilesLaw : Prop :=
allB (fun x => allB (fun e =>
  pair x e))
.
Definition DecodeLaw : Prop :=
allB (fun x => allB (fun y => allB (fun e =>
  implies (hidden x y e)
  (eqB (switch x y e) (skill x y)))))
.
Definition OneLaw : Prop :=
allQ (fun q =>
  deny (solves q))
.
Definition SquareLaw : Prop :=
allN (fun k =>
  iffP (ordinary k) (leN 3 k))
.

Theorem public_law : PublicLaw.
Proof. exact Verdict.both_iff. Qed.
Theorem work_law : WorkLaw.
Proof. exact Work.cost_iff. Qed.
Theorem projection_law : ProjectionLaw.
Proof. exact Shape.projection. Qed.
Theorem row_law : RowLaw.
Proof. exact Shape.other. Qed.
Theorem fixed_law : FixedLaw.
Proof. exact Price.restrict. Qed.
Theorem diagonal_law : DiagonalLaw.
Proof. exact Price.diagonal. Qed.
Theorem control_law : ControlLaw.
Proof. exact Price.add_control. Qed.
Theorem price_law : PriceLaw.
Proof. exact Price.price. Qed.
Theorem singleton_law : SingletonLaw.
Proof. exact Pairing.closed. Qed.
Theorem mirror_law : MirrorLaw.
Proof. exact Pairing.diag. Qed.
Theorem workers_law : WorkersLaw.
Proof. exact Pairing.workers. Qed.
Theorem profiles_law : ProfilesLaw.
Proof. exact Pairing.pairs. Qed.
Theorem decode_law : DecodeLaw.
Proof. exact Pairing.decode. Qed.
Theorem one_law : OneLaw.
Proof. exact Pairing.one_fails. Qed.
Theorem square_law : SquareLaw.
Proof. exact Pairing.free. Qed.
