From Stdlib Require Import Arith Lia List Bool.
Require Import FirstOffer Turns Reach.
Import ListNotations.
Definition correct n rank L:=
 forall h,valid n h->lawful rank 2 h->forall i,i<n->0<run rank 2 h i->
    (charge L(after L h)i=true <-> ~In i h).
Definition serves n m rank:=exists L,bounded n m L /\ correct n rank L.
Definition live r h i:=0<run r 2 h i.
Definition mark L q x:=if charge L q x then 0 else 1.
Definition matchList n L q h:=forall x,x<n->(mark L q x=1<->In x h).
Definition starts L x y:=after L [y;x].
Definition joined L x y:=starts L x y=starts L y x.
Definition led n r L q x:=
 exists h,valid n h /\ lawful r 2 h /\ hd_error h=Some x /\ after L h=q /\
   forall u,In u h->mark L q u=1.
Lemma binary L q i:mark L q i<=1.
Proof. unfold mark. destruct(charge L q i);lia. Qed.

Theorem never r h x:run r 2 h x=3<->~In x h.
Proof.
 assert(cap:forall v,fit (S x) 2 (run r 2 v)).
 { induction v as [|i t ih];[intros j _;reflexivity|apply step_fit;exact ih]. }
 induction h as [|i h ih];[cbn;intuition|].
 specialize(cap h x ltac:(lia)). cbn [run In]. unfold update.
 destruct(Nat.eq_dec x i)as [->|ne];[intuition lia|].
 unfold fade. destruct(Nat.eqb_spec (run r 2 h x)3),
   (r && (run r 2 h i<=?2) && (run r 2 h x<=?run r 2 h i));intuition lia.
Qed.
Lemma allowedNew r h x (fresh:~In x h):live r h x.
Proof. unfold live. rewrite(proj2(never _ _ _)fresh). lia. Qed.
Lemma newest r x h:live r(x::h)x.
Proof. unfold live. cbn [run]. unfold update. destruct(Nat.eq_dec x x);lia. Qed.
Lemma penultimate r x y h:live r(y::x::h)x.
Proof.
 unfold live. cbn [run]. unfold update at 1.
 destruct(Nat.eq_dec x y);[lia|].
 assert(e:update r 2 (run r 2 h)x x=2)by(unfold update;destruct(Nat.eq_dec x x);congruence).
 rewrite e. unfold fade. cbn [Nat.eqb]. destruct(r&&_&&_);lia.
Qed.
Lemma canTell n r L h x (ok:correct n r L)(v:valid n h)(g:lawful r 2 h)
 (hx:x<n)(go:live r h x):mark L(after L h)x=1<->In x h.
Proof.
 specialize(ok _ v g x hx go). unfold mark. destruct(charge L(after L h)x),
  (in_dec Nat.eq_dec x h);intuition discriminate.
Qed.
Lemma present n r L h x (ok:correct n r L)(v:valid n h)(g:lawful r 2 h)
 (hx:x<n)(yes:mark L(after L h)x=1):In x h.
Proof.
 destruct(in_dec Nat.eq_dec x h);[assumption|].
 exact(proj1(canTell _ _ _ _ _ ok v g hx(allowedNew _ _ _ n0))yes).
Qed.
Lemma head_valid n x (hx:x<n):valid n [x].
Proof. intros y [<-|bad];[assumption|contradiction]. Qed.
Lemma head_safe r x:lawful r 2 [x].
Proof. split;[exact I|apply allowedNew;cbn;tauto]. Qed.
Lemma pair_safe r x y:lawful r 2 [y;x].
Proof.
 split;[apply head_safe|]. destruct(Nat.eq_dec x y)as [->|ne];[apply newest|].
 apply allowedNew. cbn. tauto.
Qed.
Lemma startView n r L (ok:correct n r L):matchList n L (start L)[].
Proof.
 intros i hi. exact(canTell n r L [] i ok ltac:(intros j bad;contradiction) I hi
   (allowedNew r [] i ltac:(cbn;tauto))).
Qed.
Lemma singleView n r L x (ok:correct n r L)(hx:x<n):
 matchList n L (after L[x])[x].
Proof.
 intros i hi. apply(canTell _ _ _ _ _ ok (head_valid _ _ hx)(head_safe r x)hi).
 destruct(Nat.eq_dec x i)as [->|ne];[apply newest|apply allowedNew;cbn;tauto].
Qed.
Lemma pairView n r L x y (ok:correct n r L)(hx:x<n)(hy:y<n):
 matchList n L (starts L x y)[y;x].
Proof.
 intros i hi. apply(canTell _ _ _ _ _ ok (TwoTurns.valid_cons _ _ _ hy(head_valid _ _ hx))
    (pair_safe _ _ _)hi).
 destruct(Nat.eq_dec y i)as [->|ne];[apply newest|].
 destruct(Nat.eq_dec x i)as [->|neq];[apply penultimate|].
 apply allowedNew. cbn. tauto.
Qed.
Lemma push n r L h z x (ok:correct n r L)(v:valid n h)(g:lawful r 2 h)
 (hz:z<n)(go:live r h z)(last:hd_error h=Some x):
 mark L (step L(after L h)z)x=1.
Proof.
 destruct h as [|y t];[discriminate|]. cbn in last. injection last as e. subst y.
 exact(proj2(canTell _ _ _ _ _ ok (TwoTurns.valid_cons _ _ _ hz v)(conj g go)
  (v _ (or_introl eq_refl))(penultimate r x z t))(or_intror(or_introl eq_refl))).
Qed.
Theorem triple n r L x y z (ok:correct n r L)(hx:x<n)(hy:y<n)(hz:z<n)
 (zx:z<>x)(zy:z<>y)(mer:joined L x y):
 matchList n L (step L(starts L x y)z)[z;y;x].
Proof.
 assert(u:live r [y;x]z)by(apply allowedNew;cbn;intuition congruence).
 assert(w:live r [x;y]z)by(apply allowedNew;cbn;intuition congruence).
 pose proof(TwoTurns.valid_cons _ _ _ hz(TwoTurns.valid_cons _ _ _ hy(head_valid _ _ hx)))as v.
 assert(g:lawful r 2 [z;y;x])by(split;[apply pair_safe|exact u]).
 intros i hi. split;[exact(present _ _ _ _ _ ok v g hi)|].
 intros [<-|[<-|[<-|bad]]].
 - exact(proj2(canTell _ _ _ _ _ ok v g hz(newest _ _ _))(or_introl eq_refl)).
 - exact(push _ _ _ _ _ _ ok(TwoTurns.valid_cons _ _ _ hy(head_valid _ _ hx))
    (pair_safe _ _ _)hz u eq_refl).
 - unfold joined in mer. rewrite mer.
   exact(push _ _ _ _ _ _ ok(TwoTurns.valid_cons _ _ _ hx(head_valid _ _ hy))
    (pair_safe _ _ _)hz w eq_refl).
 - contradiction.
Qed.
