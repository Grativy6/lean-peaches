From Stdlib Require Import ZArith Reals Lra Lia Classical_Prop List PeanoNat.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour Bump FineWindows OneAway Survival FineRates NewClock FourKnots FourByThree OneFaded SpareWall ReservePrice ThreeBudgets.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).

Open Scope nat_scope.
Section Transport.
Context {T V:Type}.

Fixpoint ReadAt (p:T->V->Prop) (ts:list T) (ws:list V) (b:nat) : Prop :=
  match ts,ws with
  | [],[]=>True
  | t::ts,w::ws=>(p t w /\ ReadAt p ts ws b) \/ (0<b /\ ReadAt p ts ws (b-1))
  | _,_=>False
  end.
Definition Intersects (p q:T->V->Prop) (t:T) := exists w,p t w /\ q t w.
Definition SharedWord (p q:T->V->Prop) (ts:list T) (a b:nat) :=
  exists ws,ReadAt p ts ws a /\ ReadAt q ts ws b.
Definition Common (p q:T->V->Prop) (ts:list T) (a b:nat) :=
  exists us, Sub us ts /\ length ts<=length us+a+b /\ forall t,In t us -> Intersects p q t.
Local Lemma omitOne {p q:T->V->Prop} {t:T} {ts:list T} (a b i j:nat)
    (g:i+j<a+b) (h:Common p q ts i j) : Common p q (t::ts) a b.
Proof.
  destruct h as [u [k [l w]]]. exists u. split. apply skip0. exact k.
  split;[simpl;lia|assumption].
Qed.

Theorem intersection_law {p q:T->V->Prop} (ts:list T) (a b:nat)
    (g:SharedWord p q ts a b) : Common p q ts a b.
Proof.
  revert a b g. induction ts as [|t ts ih];intros a b [ws [f s]].
  - exists []. split. constructor. split. simpl;lia. intros x g0;contradiction.
  - destruct ws as [|v vs]. contradiction.
    simpl in f,s. destruct f as [[u f]|[u f]],s as [[w s]|[w s]].
    + destruct (ih a b (ex_intro _ vs (conj f s))) as [us [sub [len ok]]].
      exists (t::us). split;[constructor;assumption|]. split;[simpl;lia|].
      intros x [<-|k]. exists v;auto. exact (ok x k).
    + apply (omitOne a b a (b-1));[lia|]. apply ih. exists vs;auto.
    + apply (omitOne a b (a-1) b);[lia|]. apply ih. exists vs;auto.
    + apply (omitOne a b (a-1) (b-1));[lia|]. apply ih. exists vs;auto.
Qed.

Theorem recover_law {p q:T->V->Prop} (hp:forall t,exists z,p t z) (hq:forall t,exists z,q t z)
    (ts:list T) (a b:nat) (g:Common p q ts a b): SharedWord p q ts a b.
Proof.
 destruct g as [us [h [len ok]]]. revert a b len ok.
 induction h as [|t u v h ih|t u v h ih];intros a b len ok;simpl in len.
 - exists []. simpl;tauto.
 - destruct (lt_dec 0 a) as [z|z].
   + destruct (ih (a-1) b (ltac:(lia)) ok) as [s [f w]].
     destruct (hq t) as [x m]. exists (x::s). simpl;tauto.
   + pose proof (counts h). destruct (ih a (b-1) (ltac:(lia)) ok) as [s [f w]].
     destruct (hp t) as [x m]. exists (x::s). simpl. assert (0<b) by lia. tauto.
 - destruct (ok t (or_introl eq_refl)) as [x [m r]].
   destruct (ih a b (ltac:(lia)) (fun u h => ok u (or_intror h))) as [s [f w]].
   exists (x::s). simpl;tauto.
Qed.

Theorem common_iff (p q:T->V->Prop) (hp:forall t,exists z,p t z) (hq:forall t,exists z,q t z)
    (ts:list T) (a b:nat) :
    SharedWord p q ts a b <-> Common p q ts a b.
Proof. exact (conj (intersection_law ts a b) (recover_law hp hq ts a b)). Qed.
End Transport.
