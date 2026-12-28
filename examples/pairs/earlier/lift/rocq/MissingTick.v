From Stdlib Require Import Arith Lia Bool List Permutation.
Require Import Meter Orbit SharedLift Windows.
Import ListNotations.

Inductive sublist:list nat->list nat->Prop:=
 | nilStep:sublist [] []
 | skip:forall t xs ts,sublist xs ts->sublist xs(t::ts)
 | retain:forall t xs ts,sublist xs ts->sublist(t::xs)(t::ts).

Definition lostMenu (ts:list nat)e:Schedules:=fun xs=>
 sublist xs ts /\ length ts<=length xs+e.
Definition robust N K e ts:=
 forall i,i+K<N->e<length(filter(hit N i(i+K))ts).

Lemma filterSub p ts:sublist(filter p ts)ts.
Proof.
 induction ts as[|t ts ih];[constructor|]. cbn[filter].
 destruct(p t);[apply retain|apply skip];assumption.
Qed.
Lemma lengthBound p xs ts (sub:sublist xs ts):
 length(filter p xs)<=length(filter p ts).
Proof.
 induction sub as[|t xs ts h ih|t xs ts h ih];[apply Nat.le_refl| |];
 cbn[filter];destruct(p t);cbn[length];lia.
Qed.
Lemma lengths (p:nat->bool)ts:
 length(filter p ts)+length(filter(fun t=>negb(p t))ts)=length ts.
Proof.
 induction ts as[|t ts ih];[reflexivity|].
 cbn[filter length];destruct(p t);cbn[negb length];lia.
Qed.
Lemma noCross N i j xs(no:~separates N i j xs):
 filter(fun t=>negb(hit N i j t))xs=xs.
Proof.
 induction xs as[|t xs ih];[reflexivity|]. cbn[filter].
 destruct(hit N i j t)eqn:h.
 - exfalso;apply no;exists t;split;[now left|now apply hit_iff].
 - cbn[negb];f_equal;apply ih. intros[u[m k]];apply no;exists u;split;[now right|exact k].
Qed.

Theorem after N K e ts:windows N K(lostMenu ts e)<->robust N K e ts.
Proof.
 split.
 - intros ok i cap.
   pose proof(lengths(hit N i(i+K))ts)as sizes.
   destruct(Nat.lt_ge_cases e(length(filter(hit N i(i+K))ts)))as[yes|lt];[assumption|].
   set(kept:=filter(fun t=>negb(hit N i(i+K)t))ts)in *.
   assert(h:lostMenu ts e kept)by(split;[apply filterSub|lia]).
   destruct(ok kept h i cap)as[t[inside cross]].
   unfold kept in inside;apply filter_In in inside;destruct inside as[_ no].
   apply(hit_iff _ _ _ _)in cross;rewrite cross in no;discriminate.
 - intros ok xs[sub lim]i cap.
   destruct(findHit N xs i(i+K))as[yes|no];[exact yes|].
   pose proof(lengthBound(fun t=>negb(hit N i(i+K)t)) _ _ sub)as le.
   rewrite(noCross _ _ _ _ no)in le.
   pose proof(lengths(hit N i(i+K))ts);specialize(ok i cap);lia.
Qed.
Theorem erasures N K e ts(pos:0<K):offered N K(lostMenu ts e)<->robust N K e ts.
Proof. rewrite(windowPrice N K _ pos);apply after. Qed.

Definition matchScore N K ts xs z i:=
 (score N ts i=?total xs)&&(i mod K=?z).
Definition locate N K ts xs z:=find(matchScore N K ts xs z)(seq 0 N).
Theorem restore N K menu ts xs i (h:readable N K menu)(use:menu ts)(lt:i<N)
 (perm:Permutation xs(record N ts i)):
 locate N K ts xs(i mod K)=Some i.
Proof.
 assert(eq:score N ts i=total xs)by(symmetry;exact(sumPerm _ _ perm)).
 unfold locate.
 destruct(find(matchScore N K ts xs(i mod K))(seq 0 N))as[j|]eqn:ans.
 - apply find_some in ans as[inside good]. apply in_seq in inside.
   unfold matchScore in good. rewrite andb_true_iff,!Nat.eqb_eq in good.
   f_equal;exact(h ts use j i ltac:(lia) lt ltac:(lia) ltac:(lia)).
 - pose proof(find_none _ _ ans i ltac:(apply in_seq;lia))as bad.
   unfold matchScore in bad. rewrite eq,!Nat.eqb_refl in bad;discriminate.
Qed.

Theorem restored N K e ts xs i (ok:robust N K e ts)(pos:0<K)(loss:lostMenu ts e xs)
 (lt:i<N)ys(order:Permutation ys(record N xs i)):
 locate N K xs ys(i mod K)=Some i.
Proof.
 exact(restore _ _ _ _ _ _ (usable _ _ _ pos(proj2(after _ _ _ _)ok)) loss lt order).
Qed.
