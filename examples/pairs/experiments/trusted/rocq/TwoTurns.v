From Stdlib Require Import Arith List Lia Bool.
Require Import FirstOffer.
Import ListNotations.

(* Use the original machine and original newest-first histories.
   The output true now means the next input is permitted. *)
Definition pass (h:list nat) i := ~In i h \/ hd_error h=Some i.
Definition correct n L:=forall h,valid n h->allowed h->forall i,i<n->
  (charge L (after L h) i=true <-> pass h i).
Definition solves n m:=exists L,bounded n m L /\ correct n L.
Definition same n (h g:list nat) :=
  hd_error h=hd_error g /\ forall i,i<n->(In i h<->In i g).
Definition two n h g :=
  forall j,j<n->(pass h j<->pass g j) /\
    (pass h j->forall i,i<n->(pass(j::h)i<->pass(j::g)i)).

Lemma original h i (ok:allowed h):allowed(i::h)<->pass h i.
Proof. unfold pass. cbn. tauto. Qed.
Lemma valid_cons n h i (hi:i<n)(v:valid n h):valid n (i::h).
Proof. intros j [<-|w];[assumption|now apply v]. Qed.
Theorem compare n L h g (ok:correct n L)(vh:valid n h)(vg:valid n g)
 (ah:allowed h)(ag:allowed g)(eq:after L h=after L g):two n h g.
Proof.
 intros j hj. assert(first:pass h j<->pass g j).
 { rewrite <-(ok h vh ah j hj),<-(ok g vg ag j hj),eq. reflexivity. }
 split;[assumption|]. intros p i hi.
 rewrite <-(ok _ (valid_cons _ _ _ hj vh)(conj p ah) i hi),
         <-(ok _ (valid_cons _ _ _ hj vg)(conj (proj1 first p) ag) i hi).
 cbn [after]. now rewrite eq.
Qed.
Lemma reverseTwo n h g (a:two n h g):two n g h.
Proof.
 intros i hi. destruct(a i hi)as [l r]. split;[now symmetry|].
 intros p j hj. symmetry. apply r;[now apply l|assumption].
Qed.
Lemma other n g i (hn:2<=n)(vg:valid n g)(missing:~In i g):
 exists j,j<n /\ j<>i /\ pass g j.
Proof.
 destruct g as [|y ys].
 - destruct(Nat.eq_dec i 0).
   + exists 1. split;[lia|]. split;[lia|left;cbn;tauto].
   + exists 0. split;[lia|]. split;[lia|left;cbn;tauto].
 - exists y. split;[apply vg;now left|]. split;[cbn in missing;tauto|right;reflexivity].
Qed.
Lemma seenAgain n h g (hn:2<=n)(vg:valid n g)(a:two n h g)i(hi:i<n):
 In i h->In i g.
Proof.
 intro old. destruct(in_dec Nat.eq_dec i g)as [yes|no];[exact yes|].
 destruct(other _ _ _ hn vg no)as [j [hj [ne go]]].
 destruct(a j hj)as [e k]. pose proof(proj2(k (proj2 e go)i hi))as u.
 assert(pass(j::g)i)by(left;cbn;tauto). specialize(u H).
 destruct u as [v|v];[exfalso;apply v;now right|cbn in v;congruence].
Qed.
Theorem recover n h g (hn:2<=n)(vh:valid n h)(vg:valid n g):
 two n h g<->same n h g.
Proof.
 split.
 - intro a. assert(mem:forall i,i<n->(In i h<->In i g)).
   { intros i hi. split;[exact(seenAgain _ _ _ hn vg a i hi)|
      exact(seenAgain _ _ _ hn vh (reverseTwo _ _ _ a)i hi)]. }
   split;[|assumption]. destruct h as [|x xs].
   + destruct g as [|x xs];[reflexivity|].
     specialize(mem x (vg _ (or_introl eq_refl))). cbn in mem. tauto.
   + pose proof(vh x(or_introl eq_refl))as hx.
     pose proof(proj1(mem _ hx)(or_introl eq_refl))as seen.
     destruct(proj1(proj1(a x hx))(or_intror eq_refl));[contradiction|now symmetry].
 - intros [e mem] j hj. unfold pass. split.
   + now rewrite e,(mem _ hj).
   + intros _ i hi. cbn. rewrite(mem _ hi). tauto.
Qed.
