From Stdlib Require Import Arith Lia Bool List.
Require Import Meter Orbit SharedLift Windows MissingTick.
Import ListNotations.
Definition ticks:=[0;4;8;12;16;20].
Definition posted K:=offered 12 K(lostMenu ticks 1).
Definition hidden K:=
 exists label,Fits 12 K label /\
  forall xs ys,lostMenu ticks 1 xs->lostMenu ticks 1 ys->forall i j,i<12->j<12->
    record 12 xs i=record 12 ys j->label i=label j->i=j.
Definition blindRead (label:nat->nat):=
  forall xs ys,lostMenu ticks 1 xs->lostMenu ticks 1 ys->forall i j,i<12->j<12->
    score 12 xs i=score 12 ys j->label i=label j->i=j.

Theorem resilient:robust 12 4 1 ticks.
Proof.
 intros i hi;do 8(destruct i as[|i];[vm_compute;lia|]);lia.
Qed.
Theorem postedPrice K:posted K<->4<=K.
Proof.
 split.
 - intro ok.
   destruct(Nat.le_gt_cases 4 K)as[done|h];[exact done|].
   assert(same:lostMenu ticks 1 ticks).
   { split;[unfold ticks;repeat apply retain;constructor|lia]. }
   destruct(needed _ _ _ ok ticks same 0 ltac:(lia))as[t[mem[p q]]].
   cbn[ticks In]in mem.
   assert(t mod 12<=8)by(destruct mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;lia).
   lia.
 - intro h. apply(windowPrice 12 K(lostMenu ticks 1) ltac:(lia)).
   intros xs loss i hi.
   destruct(proj2(after _ _ _ _)resilient xs loss i ltac:(lia))as[t[mem[p q]]].
   exists t;split;[exact mem|unfold splits;lia].
Qed.

Definition remaining i:=if i<?4 then [4;8;12;16;20] else [0;4;8;12;16].
Definition shared:=[0;0;1;1;1].
Theorem veil i(lt:i<8):
 lostMenu ticks 1(remaining i) /\ record 12(remaining i)i=shared.
Proof.
 split.
 - unfold remaining,ticks. destruct(i<?4);split;try(vm_compute;lia).
   + apply skip;repeat apply retain;constructor.
   + repeat apply retain;apply skip;constructor.
 - do 8(destruct i as[|i];[reflexivity|]);lia.
Qed.

Lemma shrink xs ts N i M(sub:sublist xs ts)
 (bound:forall t,In t ts->reading N t i<=M):
 score N xs i<=score N ts i /\
 score N ts i+M*length xs<=score N xs i+M*length ts.
Proof.
 induction sub as[|t l r sub ih|t l r sub ih];[lia| |].
 - specialize(ih(fun u hu=>bound u(or_intror hu))).
   specialize(bound t(or_introl eq_refl)).
   change(score N l i<=reading N t i+score N r i /\
      reading N t i+score N r i+M*length l<=score N l i+M*S(length r));nia.
 - specialize(ih(fun u hu=>bound u(or_intror hu))).
   change(reading N t i+score N l i<=reading N t i+score N r i /\
     reading N t i+score N r i+M*S(length l)<=reading N t i+score N l i+M*S(length r));nia.
Qed.

Lemma band xs i(loss:lostMenu ticks 1 xs)(hi:i<12):
 (i<4->score 12 xs i<=3) /\ (8<=i->5<=score 12 xs i).
Proof.
 assert(ceil:forall t,In t ticks->reading 12 t i<=2).
 { intros t mem.
   assert(upper:t<=20)by(unfold ticks in mem;cbn[In]in mem;lia).
   pose proof(Nat.div_mod(i+t)12 ltac:(lia));unfold reading;lia. }
 destruct(shrink _ _ _ _ _ (proj1 loss)ceil)as[low high].
 pose proof(proj2 loss).
 split.
 - intro h. assert(val:score 12 ticks i=3)by(do 4(destruct i as[|i];[reflexivity|]);lia).
   lia.
 - intro h. assert(val:score 12 ticks i=7).
   { do 8(destruct i as[|i];[lia|]). do 4(destruct i as[|i];[reflexivity|]);lia. }
   lia.
Qed.

Theorem blind:blindRead(fun i=>i mod 8).
Proof.
 intros xs ys x y i j hi hj eq modEq.
 destruct(band _ _ x hi)as[a b]. destruct(band _ _ y hj)as[c d].
 destruct(Nat.lt_trichotomy i j)as[lt|[e|gt]];[|exact e|].
 - pose proof(sameDigit 8 i j ltac:(lia)lt modEq);lia.
 - pose proof(sameDigit 8 j i ltac:(lia)gt(eq_sym modEq));lia.
Qed.
Theorem hiddenPrice K:hidden K<->8<=K.
Proof.
 split.
 - intros[label[fit ok]].
   destruct(Nat.le_gt_cases 8 K)as[done|h];[exact done|].
   assert(bound:8<=K).
   { apply(capacity 8 K label).
     - intros i hi;apply fit;lia.
     - intros i j li lj eq.
       destruct(veil i li)as[a b]. destruct(veil j lj)as[c d].
       exact(ok _ _ a c i j ltac:(lia)ltac:(lia)(eq_trans b(eq_sym d))eq). }
   exact bound.
 - intro le;exists(fun i=>i mod 8);split.
   + intros i _;pose proof(Nat.mod_upper_bound i 8 ltac:(lia));lia.
   + intros xs ys x y i j hi hj eq.
     exact(blind xs ys x y i j hi hj(f_equal total eq)).
Qed.
