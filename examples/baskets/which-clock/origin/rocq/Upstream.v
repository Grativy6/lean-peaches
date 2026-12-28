From Stdlib Require Import ZArith Reals Lra Lia Classical_Prop List PeanoNat.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour Bump FineWindows OneAway Survival FineRates NewClock FourKnots FourByThree OneFaded SpareWall ReservePrice ThreeBudgets BadValue Delivered.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).

Open Scope nat_scope.
Definition Word := (list (option Z)*list (option Z))%type.
Definition MayPrint (n r:nat) (x y:list K) (p q d:Q) (s:Word) :=
  exists i j:nat, i+j<=r /\ ReadAt (PrintAt n p d) x (fst s) i /\ ReadAt (PrintAt n q d) y (snd s) j.
Definition Reliable {U:Type} (f:Word->U) (n a b:nat) (x y:list K) :=
  forall p q d, Allowed p q d -> forall s t,
    MayPrint n a x y originX originY base s ->
    MayPrint n b x y p q d t -> f s = f t -> Hyper p q d.

Theorem joint_law (n a b:nat) (x y:list K) (p q d:Q) :
   SamePacket n a b x y p q d <->
   exists s, MayPrint n a x y originX originY base s /\ MayPrint n b x y p q d s.
Proof.
 split.
 - intros [i [j [k [l [h [g [[u [r t]] [v [m w]]]]]]]]].
   exists (u,v). split;[exists i,k|exists j,l];simpl;tauto.
 - intros [s [[i [k [h [r m]]]] [j [l [g [t w]]]]]].
   exists i,j,k,l. split;[assumption|]. split;[assumption|].
   split;[exists (fst s)|exists (snd s)];tauto.
Qed.

Section Sources.
Context {U:Type} {f:Word->U} {n a b:nat} {x y:list K}.

Theorem source_law (h:Reliable f n a b x y) : Protected n a b x y.
Proof.
 intros p q d ok shared.
 destruct (proj1 (joint_law _ _ _ _ _ _ _ _) shared) as [s [g v]].
 exact (h _ _ _ ok s s g v eq_refl).
Qed.

Theorem reversible_law (inj:forall s t, f s=f t->s=t) :
    Reliable f n a b x y <-> Protected n a b x y.
Proof.
 split;[apply source_law|].
 intros h p q d ok s t v w e.
 apply (h p q d ok). apply joint_law.
 rewrite <-(inj s t e) in w. exists s. auto.
Qed.

End Sources.

Theorem one_source_law {U:Type} {n:nat} {x y:list K} (live:LegalMenu x y) (nd:NoDup y) (encode:Word->U) :
    ~ Reliable encode n 1 1 x y.
Proof. intro g. exact (one_each_law n x y live nd (source_law g)). Qed.
Theorem full_cost_law {U:Type} {f:Word->U} (n t:nat) (inj:forall s z, f s=f z->s=z) :
    (exists x y:list K, LegalMenu x y /\ Reliable f n 1 1 x y /\ length x+length y<=t) <->
    8<=n /\ (if le_dec n 11 then 17 else 13) <= t.
Proof.
 rewrite <-(hidden_law n t). split.
 - intros [x [y [ok [r h]]]]. exists x,y. exact (conj ok (conj (source_law r) h)).
 - intros [x [y [ok [r h]]]]. exists x,y.
   exact (conj ok (conj (proj2 (reversible_law inj) r) h)).
Qed.
