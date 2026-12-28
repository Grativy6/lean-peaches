From Stdlib Require Import Arith List Bool Lia.
Require Import Arrows Sheet Bounds.
Require Sections Play.

Definition blend (a b:Play.Setting)i j k:Label:=fun t=>
 Nat.min(Sections.before b t+Sections.before a j)
        (Sections.before a t+Sections.before b i+k).
Definition realize a b i j k:=switches(blend a b i j k).
Definition can r i j k:=exists w,fits r w /\ Sections.tally i j w=k.
Definition total n r k:=exists w,fits r w /\ Sections.before w n=k.

Lemma closed n r a b(ok:located n r)(left:fits r a)(right:fits r b)i j k:
 respects(graph n r)(blend a b i j k).
Proof.
 intros x y p q edge. pose proof(proj1(precise _ _ ok _)left _ _ _ _ edge).
 pose proof(proj1(precise _ _ ok _)right _ _ _ _ edge).
 unfold blend;lia.
Qed.
Theorem pack n r i j k a b(ok:located n r)(ij:i<=j)(endAt:j<=n)
 (left:fits r a)(right:fits r b)(lo:Sections.tally i j a<=k)(hi:k<=Sections.tally i j b):
 fits r(realize a b i j k) /\ Sections.tally i j(realize a b i j k)=k.
Proof.
 pose proof(closed _ _ _ _ ok left right i j k)as law.
 split;[exact(model _ _ _ ok law)|].
 pose proof(real _ _ _ _ law(Nat.le_trans _ _ _ ij endAt))as atI.
 pose proof(real _ _ _ _ law endAt)as atJ.
 unfold Sections.tally in lo,hi|-*. rewrite(Nat.min_l i j ij),(Nat.max_r i j ij)in lo,hi|-*.
 pose proof(proj1(Sections.span a i j ij)). pose proof(proj1(Sections.span b i j ij)).
 unfold realize. unfold blend in atI,atJ|-*. lia.
Qed.
Theorem interval n r i j k x y(ok:located n r)(ij:i<=j)(endAt:j<=n)
 (l:can r i j x)(u:can r i j y)(lo:x<=k)(hi:k<=y):can r i j k.
Proof.
 destruct l as[a [left <-]]. destruct u as[b [right <-]].
 exists(realize a b i j k). exact(pack _ _ _ _ _ _ _ ok ij endAt left right lo hi).
Qed.

Lemma origin i w:Sections.tally 0 i w=Sections.before w i.
Proof. unfold Sections.tally. rewrite Nat.min_l,Nat.max_r by lia. cbn [Sections.before];lia. Qed.
Lemma assemble n r i k a b(ok:located n r)(hi:i<=n)(left:fits r a)(right:fits r b)
 (l:Sections.before a i<=k)(u:k<=Sections.before b i):total i r k.
Proof.
 rewrite <-(origin i a)in l. rewrite <-(origin i b)in u.
 destruct(pack _ _ _ _ _ _ _ ok (Nat.le_0_l _)hi left right l u)as[s eq].
 rewrite origin in eq. eexists;split;eassumption.
Qed.
Theorem spectrum n r a b(ok:located n r)(proof:certificate n r a b)i(hi:i<=n)k:
 total i r k<->Sections.before a i<=k /\ k<=Sections.before b i.
Proof.
 split.
 - intros[w [v <-]]. exact(pinned _ _ _ _ _ _ ok proof v hi).
 - intros[l u]. exact(assemble _ _ _ _ _ _ ok hi(proj1(proj1 proof))(proj1(proj2 proof))l u).
Qed.
Definition capTicket n r a b:=
 fits r a /\ fits r b /\
 (exists p q,Route(graph n r)n 0 p q /\ Sections.before a n+p=q) /\
 (exists p q,Route(graph n r)0 n p q /\ Sections.before b n+q=p).
Theorem reduce n r a b(proof:certificate n r a b):capTicket n r a b.
Proof.
 destruct proof as[[x left][y right]]. split;[exact x|]. split;[exact y|].
 split;[apply left|apply right];lia.
Qed.
Theorem finalRange n r a b(ok:located n r)(ticket:capTicket n r a b)k:
 total n r k<->Sections.before a n<=k /\ k<=Sections.before b n.
Proof.
 destruct ticket as[left [right [[p [q [down x]]][u [v [up y]]]]]].
 split.
 - intros[w [m <-]]. apply(precise _ _ ok)in m.
   pose proof(debit _ _ _ _ _ _ m down). pose proof(debit _ _ _ _ _ _ m up).
   assert(Sections.before w 0=0)by reflexivity. lia.
 - intros[l h]. exact(assemble _ _ _ _ _ _ ok (Nat.le_refl n)left right l h).
Qed.
