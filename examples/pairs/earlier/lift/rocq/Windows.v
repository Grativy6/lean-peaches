From Stdlib Require Import Arith Lia Bool List.
Require Import Meter Orbit SharedLift.
Import ListNotations.

Definition Schedules:=list nat->Prop.
Definition score N ts i:=total(record N ts i).
Definition splits N i j t:=i+t mod N<N /\ N<=j+t mod N.
Definition separates N i j ts:=exists t,In t ts /\ splits N i j t.
Definition windows N K(menu:Schedules):=
 forall ts,menu ts->forall i,i+K<N->separates N i(i+K)ts.
Definition offered N K(menu:Schedules):=
 exists label,Fits N K label /\ forall ts,menu ts->forall i j,i<N->j<N->
    record N ts i=record N ts j->label i=label j->i=j.
Definition readable N K(menu:Schedules):=
 forall ts,menu ts->forall i j,i<N->j<N->
    score N ts i=score N ts j->i mod K=j mod K->i=j.

Lemma rise N t i j(le:i<=j)(hi:j<N):reading N t i<=reading N t j.
Proof. destruct(splitAt N i t ltac:(lia)),(splitAt _ _ t hi);lia. Qed.

Lemma grows N ts i j(le:i<=j)(hi:j<N):score N ts i<=score N ts j.
Proof.
 induction ts as[|t ts ih];[apply Nat.le_refl|].
 change(reading N t i+score N ts i<=reading N t j+score N ts j).
 apply Nat.add_le_mono;[now apply rise|exact ih].
Qed.
Theorem strict N ts i j(le:i<=j)(hi:j<N)(hit:separates N i j ts):
 score N ts i<score N ts j.
Proof.
 induction ts as[|t ts ih];[destruct hit as[?[[] _]]|].
 change(reading N t i+score N ts i<reading N t j+score N ts j).
 destruct hit as[v[[eq|inside]yes]].
 - subst v. pose proof(proj2(cut N i j t ltac:(lia)hi le)yes).
   pose proof(grows _ ts _ _ le hi). pose proof(rise _ t _ _ le hi). lia.
 - specialize(ih(ex_intro _ v (conj inside yes))).
   pose proof(rise _ t _ _ le hi). lia.
Qed.
Theorem silent N ts i j(le:i<=j)(hi:j<N)(miss:~separates N i j ts):
 record N ts i=record N ts j.
Proof.
 apply record_same. intros t mem.
 destruct(Nat.eq_dec(reading N t i)(reading N t j))as[yes|ne];[assumption|].
 exfalso;apply miss;exists t;split;[assumption|].
 exact(proj1(cut N i j t ltac:(lia)hi le)ne).
Qed.

Definition hit N i j t:=(i+t mod N<?N)&&(N<=?j+t mod N).
Lemma hit_iff N i j t:hit N i j t=true<->splits N i j t.
Proof. unfold hit,splits;rewrite Bool.andb_true_iff,Nat.ltb_lt,Nat.leb_le;tauto. Qed.
Lemma findHit N ts i j:separates N i j ts \/ ~separates N i j ts.
Proof.
 destruct(existsb(hit N i j)ts)eqn:H.
 - apply existsb_exists in H as[t[p q]];left;exists t;split;[assumption|now apply hit_iff].
 - right;intros[t[p q]].
   assert(existsb(hit N i j)ts=true).
   { apply existsb_exists;exists t;split;[assumption|now apply hit_iff]. }
   congruence.
Qed.

Theorem needed N K menu(h:offered N K menu):windows N K menu.
Proof.
 destruct h as[label[fit ok]].
 intros ts use i last. destruct(findHit N ts i(i+K))as[good|no];[assumption|].
 assert(all:forall p,p<=K->record N ts i=record N ts(i+p)).
 { intros p lp. apply silent;try lia.
   intros[t[m[l r]]]. apply no;exists t;unfold splits;split;[assumption|lia]. }
 assert(bad:S K<=K).
 { apply(capacity _ _ (fun p=>label(i+p))).
   - intros p lp;apply fit;lia.
   - intros p q lp lq eq.
     specialize(ok ts use (i+p)(i+q)ltac:(lia)ltac:(lia)
       (eq_trans(eq_sym(all p ltac:(lia)))(all q ltac:(lia)))eq);lia. }
 lia.
Qed.
Lemma sameDigit K i j(pos:0<K)(le:i<j)(eq:i mod K=j mod K):i+K<=j.
Proof.
 pose proof(Nat.div_mod i K ltac:(lia)). pose proof(Nat.div_mod j K ltac:(lia)).
 assert(i/K<j/K)by(destruct(Nat.le_gt_cases(j/K)(i/K));nia). nia.
Qed.
Theorem usable N K menu(pos:0<K)(h:windows N K menu):readable N K menu.
Proof.
 intros ts use i j li lj scoreEq digitEq.
 assert(check:forall a b,a<b->b<N->a mod K=b mod K->score N ts a<score N ts b).
 { intros a b lt hb e.
   pose proof(sameDigit _ _ _ pos lt e)as step.
   apply Nat.lt_le_trans with(score N ts(a+K)).
   - apply strict;[lia|lia|exact(h ts use a ltac:(lia))].
   - now apply grows. }
 destruct(Nat.lt_trichotomy i j)as[lt|[eq|gt]];[|exact eq|].
 - specialize(check _ _ lt lj digitEq);lia.
 - specialize(check _ _ gt li(eq_sym digitEq));lia.
Qed.
Theorem send N K menu(pos:0<K)(h:readable N K menu):offered N K menu.
Proof.
 exists(fun i=>i mod K);split.
 - intros;unfold Fits;intros;apply Nat.mod_upper_bound;lia.
 - intros ts use i j li lj eq.
   exact(h ts use i j li lj (f_equal total eq)).
Qed.
Theorem windowPrice N K menu(pos:0<K):offered N K menu<->windows N K menu.
Proof.
 split;[apply needed|intro h;apply send;[assumption|now apply usable]].
Qed.
