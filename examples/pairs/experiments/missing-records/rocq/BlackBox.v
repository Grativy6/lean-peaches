From Stdlib Require Import Arith Lia List Bool.
Require Import FirstOffer Turns Reach Offers Listener Price Canonical Tables Pulse Openings Quota Route.
Import ListNotations.

Definition linked n L q u:=
 (q=start L /\ u=0) \/
 exists x y,x<n /\ y<n /\ q=loc L x y /\ u=slot n x y.

Lemma next n L p q u z (ok:rules n L p)(links:linked n L q u)(hz:z<n):
 charge L q z=charge(listener n p)u z /\
 linked n L(step L q z)(step(listener n p)u z).
Proof.
 destruct links as [[-> ->]|[x [y [hx [hy [-> ->]]]]]].
 - destruct(proj1 ok z hz)as [mark first]. split.
   + change(charge L(start L)z=true). unfold Offers.mark in mark.
     destruct(charge L(start L)z);congruence.
   + right. exists z,z. repeat split;try assumption;reflexivity.
 - destruct(proj2 ok x y z hx hy hz)as [answer step'].
   split.
   + apply Bool.eq_true_iff_eq. rewrite(table _ _ _ hx hy). unfold mark in answer.
     destruct(charge L(loc L x y)z);intuition lia.
   + rewrite step',(turn _ _ _ hx hy). destruct((z=?y)&&p x y).
     * right. exists x,y. auto.
     * right. exists y,z. auto.
Qed.

Theorem followsTable n L p q u (ok:rules n L p)(links:linked n L q u)
 l (v:valid n l):
 transcript L l q=transcript(listener n p)l u.
Proof.
 revert q u links v. induction l as [|z l ih];intros q u links v;[reflexivity|].
 destruct(next _ _ _ _ _ _ ok links (v z(or_introl eq_refl)))as [answer more].
 cbn [transcript]. rewrite answer. f_equal. apply ih;[exact more|intros i hi;apply v;now right].
Qed.
Theorem atInput n L p z (ok:rules n L p) h (v:valid n h)(hz:z<n):
 charge L(after L h)z=charge(listener n p)(after(listener n p)h)z.
Proof.
 assert(links:linked n L(after L h)(after(listener n p)h)).
 { induction h as [|i t ih].
   - left. split;reflexivity.
   - specialize(ih ltac:(intros j mem;apply v;now right)).
     exact(proj2(next _ _ _ _ _ _ ok ih (v i(or_introl eq_refl)))). }
 exact(proj1(next _ _ _ _ _ _ ok links hz)).
Qed.

Definition member n L:=bounded n(1+n*n)L /\ Offers.correct n false L.
Definition passes n (S:Plan) L:=
 forall e,In e S->transcript L(fst e::snd e)(start L)=log n keepAll e.
Definition sound n S:=
 forall L,member n L->passes n S L->Offers.correct n true L.

Theorem unnamed n S (many:5<=n)(input:ready n S):sound n S<->covers n S.
Proof.
 destruct(Pulse.complete _ _ input)as [_ detection]. split.
 - intro sure. apply detection. intros f observations.
   assert(original:member n(listener n f)).
   { split;[apply fitMachine;lia|]. apply correctListener. discriminate. }
   pose proof(sure _ original (fun s hs=>observations s hs))as new.
   exact(proj1(allowedChoices _ _ _)new eq_refl).
 - intros cover M base seen.
   pose proof(proj2(proj2(classify _ _ _ (proj2 base)(proj1 base)many)))as shape.
   assert(eq:sameLog n S(choice M)keepAll).
   { intros s hs. destruct(input s hs)as [first rest].
     assert(link:linked n M(start M)0)by(left;split;reflexivity).
     pose proof(followsTable _ _ _ _ _ shape link _ (TwoTurns.valid_cons _ _ _ first rest))as f.
     exact(eq_trans(eq_sym f)(seen _ hs)). }
   assert(canonical:Offers.correct n true(listener n(choice M))).
   { apply allowedChoices. intros _. exact(proj2 detection cover _ eq). }
   intros h v valid i hi legal. rewrite(atInput _ _ _ _ shape h v hi).
   exact(canonical _ v valid _ hi legal).
Qed.

(* The test plan S describes the path taken with the all-keep respondent.
   Any other respondent with identical replies has to give the same verdict. *)
Definition testedEnough n S (verdict:Machine->bool):=
 verdict(listener n keepAll)=true /\
 (forall L, member n L->passes n S L->verdict L=verdict(listener n keepAll)) /\
 (forall L, member n L->verdict L=true->Offers.correct n true L).

Theorem acceptingPath n S verdict (many:5<=n)(ok:permitted n S)
 (honest:testedEnough n S verdict):needed n<=length S /\ bill n<=total S.
Proof.
 assert(soundness:sound n S).
 { intros L mem passes'. apply(proj2(proj2 honest)L mem).
   exact(eq_trans(proj1(proj2 honest)L mem passes')(proj1 honest)). }
 pose proof(proj1(unnamed _ _ many (available _ _ ok))soundness)as cover.
 pose proof(Quota.lower n S ltac:(lia)ok cover). tauto.
Qed.
