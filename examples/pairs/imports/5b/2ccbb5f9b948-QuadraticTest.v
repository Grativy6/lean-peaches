(* The indeterminate of the integer certificates is a real trace s.
   When E(s)=0, replace X^2 by s X - N(s)/D(s) in the original polynomial.
   Read two coefficients per step to charge the denominator only once. *)
From Stdlib Require Import Reals ZArith List Psatz Bool.
Require Import Denominators IntegerForms Canonical53 QuadraticFrame TraceWindows.
Import ListNotations.
Open Scope Z_scope.

Definition X : pol := [0;1].
Definition triple := (pol*pol*pol)%type.
Fixpoint reduce_pair (p:pol) (d t:pol) : triple :=
  match p with
  | []=>([1],[],[])
  | [a]=>([1],[a],[])
  | a::b::l=>
     let '(v,r,y):=reduce_pair l d t in
     let w:=mulp d v in let s:=add r (0::y) in
     (w,minus (times a w) (mulp t s),
        add (minus (times b w) (mulp t y)) (0::mulp d s))
  end.

Definition vanishes f p := forallb (Z.eqb 0) (red f p).
Definition check p f d t :=
  let '(_,r,y):=reduce_pair p d t in vanishes f r && vanishes f y.
Definition discr d t := minus (times 4 t) (0::0::d).
Definition side p i := positive p i.
Definition acceptable f d t i := cross (mon f) i &&
  ((side d i && side (discr d t) i) ||
    (side (times (-1) d) i && side (times (-1) (discr d t)) i)).
Fixpoint separated (xs:list Z) :=
  match xs with
  | []=>true
  | a::l=>forallb (fun b=>a+1<?b) l && separated l
  end.

Open Scope R_scope.

Lemma two_step (T:pol->Prop) (e:T []) (one:forall a,T [a])
    (two:forall a b p,T p->T (a::b::p)) p : T p.
Proof.
  revert p. fix h 1. intros [|a [|b p]];[exact e|apply one|].
  apply two,h.
Qed.

Theorem calculation p d t s u (nz:read d s<>0) (eq:read t s=read d s*u) :
  let '(v,r,y):=reduce_pair p d t in
  read v s<>0 /\ read r s=read v s*fst (reduce2 p (s,u)) /\
     read y s=read v s*snd (reduce2 p (s,u)).
Proof.
  induction p as [|a|a b l ih] using two_step.
  - cbn [reduce_pair read reduce2 fold_right fst snd];repeat split;lra.
  - cbn [reduce_pair read reduce2 fold_right fst snd];repeat split;try lra;ring.
  - cbn [reduce_pair]. destruct (reduce_pair l d t) as [[v r] y].
    destruct ih as [q [A Y]].
    change (reduce2 (a::b::l) (s,u)) with
     (IZR a-u*(fst (reduce2 l (s,u))+s*snd (reduce2 l (s,u))),
      IZR b-u*snd (reduce2 l (s,u))+s*(fst (reduce2 l (s,u))+s*snd (reduce2 l (s,u)))).
    cbn [fst snd]. rewrite minus_at,plus,minus_at,!scale,!mul,!plus.
    cbn [read]. rewrite !mul,plus. cbn [read]. rewrite A,Y,eq.
    split;[apply Rmult_integral_contrapositive_currified;assumption|split;ring].
Qed.

Lemma erased f p s (big:(0<length f)%nat) (h:read (mon f) s=0)
    (e:vanishes f p=true) : read p s=0.
Proof.
  rewrite <-(reduction _ _ _ big h).
  unfold vanishes in e. induction (red f p) as [|a r ih];[reflexivity|].
  apply Bool.andb_true_iff in e. destruct e as [q l]. apply Z.eqb_eq in q;subst a.
  cbn [read]. rewrite ih by assumption. ring.
Qed.

Lemma root p f d t s u (big:(0<length f)%nat) (ok:check p f d t=true)
    (zero:read (mon f) s=0) (nz:read d s<>0) (eq:read t s=read d s*u) :
    reduce2 p (s,u)=(0,0).
Proof.
  pose proof (calculation p d t s u nz eq) as h.
  unfold check in ok. destruct (reduce_pair p d t) as [[v r] y].
  destruct h as [a [b c]]. apply Bool.andb_true_iff in ok.
  rewrite (erased _ _ _ big zero (proj1 ok)) in b.
  rewrite (erased _ _ _ big zero (proj2 ok)) in c.
  destruct (reduce2 p (s,u)) as [r0 r1]. cbn [fst snd] in *.
  f_equal;apply (Rmult_eq_reg_l (read v s));lra.
Qed.

Lemma compare p q i u (t:((side p i && side q i) ||
      (side (times (-1) p) i && side (times (-1) q) i))=true)
    (m:0<=u<=1) :
    0<read p (point i u)*read q (point i u).
Proof.
  unfold side in t.
  apply Bool.orb_true_iff in t. destruct t as [h|h];apply Bool.andb_true_iff in h;
    destruct h as [a b];pose proof (sign _ _ a u m) as e;pose proof (sign _ _ b u m) as g.
  - now apply Rmult_lt_0_compat.
  - rewrite scale in e,g. change (IZR (-1)) with (-1) in e,g. nra.
Qed.

Lemma witness p f d t i (big:(0<length f)%nat) (ok:check p f d t=true)
    (target:acceptable f d t i=true) :
    exists q, IZR i<=16*fst q<=IZR i+1 /\ genuine p q.
Proof.
  apply Bool.andb_true_iff in target. destruct target as [h e].
  destruct (solve _ _ h) as [u [inside zero]].
  pose proof (compare d (discr d t) i u e inside) as a.
  set (s:=point i u) in *.
  unfold discr in a. rewrite minus_at,scale in a. cbn [read] in a.
  assert (nz:read d s<>0) by (intro ne;rewrite ne in a;nra).
  set (v:=read t s / read d s).
  assert (eq:read t s=read d s*v) by (unfold v;field;assumption).
  exists (s,v). split.
  - cbn [fst]. unfold s,point; lra.
  - split;[|apply (root _ _ _ _ _ _ big ok zero nz eq)].
    cbn [fst snd]. rewrite eq in a.
    apply (Rmult_lt_reg_l ((read d s)^2));[nra|nra].
Qed.

Theorem certify p f d t starts (big:(0<length f)%nat)
    (ok:check p f d t=true) (regions:forallb (acceptable f d t) starts=true)
    (apart:separated starts=true) : profile p (length starts).
Proof.
  assert (all:exists qs:list quad, length qs=length starts /\ NoDup (map fst qs) /\
           Forall (genuine p) qs /\ forall q,In q qs->exists i,In i starts /\ IZR i<=16*fst q<=IZR i+1).
  { induction starts as [|i l ih].
    - exists [];split;[reflexivity|split;[constructor|split;[constructor|intros _ []]]].
    - apply Bool.andb_true_iff in regions,apart.
      destruct (witness p f d t i big ok (proj1 regions)) as [q [a b]].
      destruct (ih (proj2 regions) (proj2 apart)) as [qs [len [nd [prop lab]]]].
      exists (q::qs). split;[simpl;congruence|]. split.
      + constructor;[|assumption]. intro inside. apply in_map_iff in inside.
        destruct inside as [r [e h]]. destruct (lab _ h) as [j [inc bound]].
        pose proof (proj1 (forallb_forall _ _) (proj1 apart) j inc) as far.
        apply Z.ltb_lt,IZR_lt in far. rewrite plus_IZR in far. rewrite e in bound. lra.
      + split;[now constructor|]. intros r [<-|inc].
        * exists i. split;[now left|assumption].
        * destruct (lab _ inc) as [j [m lim]]. exists j;split;[now right|assumption]. }
  destruct all as [qs [len [nd [h _]]]]. exists qs;auto.
Qed.
