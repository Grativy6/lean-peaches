From Stdlib Require Import Arith PeanoNat List Bool Lia.
Require Import TwoEndorsements Source17.
Import ListNotations.

Fixpoint seen (g:graph) n x :=
  match n with
  | 0 => [x]
  | S k => x::flat_map (seen g k) (parents (g x))
  end.
Fixpoint done (g:graph) n x :=
  match n with
  | 0 => false
  | S k => known (g x) && forallb (done g k) (parents (g x))
  end.
Definition trail g n x : Trail := (seen g n x,done g n x).
Definition tells g m a b r :=
  match r with
  | accepted => m=true /\ ~meeting g a b /\ closed g a /\ closed g b
  | refused => m=false \/ meeting g a b
  | unknown => m=true /\ ~meeting g a b /\ ~(closed g a /\ closed g b)
  end.
Definition solve g m a b (vs:list nat) :=
  judge m (form (trail g (length vs+1) a) (trail g (length vs+1) b)).

Lemma visited g n x y :
  In y (seen g n x) <-> exists l,path g x y l /\ length l<=n.
Proof.
  revert x;induction n as [|n ih];intro x.
  - cbn. split.
    + intros [<-|[]]. exists [];split;[apply here|cbn;lia].
    + intros [l [p h]]. destruct l;[inversion p;auto|cbn in h;lia].
  - cbn [seen In]. rewrite in_flat_map. split.
    + intros [<-|[z [e h]]].
      * exists [];split;[apply here|cbn;lia].
      * apply ih in h. destruct h as [l [p k]]. exists (x::l).
        split;[exact (hop e p)|cbn;lia].
    + intros [l [p h]]. inversion p;subst;[left;reflexivity|].
      right. eexists;split;[eassumption|].
      apply ih. eexists;split;[eassumption|cbn in h;lia].
Qed.

Lemma finished g n x : done g n x=true <-> bounded g x n.
Proof.
  revert x;induction n as [|n ih];intro x.
  - split;[discriminate|]. intro h. specialize (h _ _ (here x)). lia.
  - cbn [done]. rewrite andb_true_iff,forallb_forall. split.
    + intros [k children] y l p. inversion p as [|a b c r e q];subst.
      * cbn;auto with arith.
      * specialize (children _ e). apply ih in children.
        specialize (children _ _ q). cbn. split;[lia|tauto].
    + intro h. split;[exact (proj2 (h _ _ (here x)))|]. intros z e.
      apply ih. intros y l p. specialize (h _ _ (hop e p)).
      cbn in h. split;[lia|tauto].
Qed.

Theorem reaches_all g x vs (v:covers g x vs) y :
    In y (seen g (length vs+1) x) <-> reaches g x y.
Proof.
  rewrite visited. split;[intros [l [p _]];now exists l|].
  intros [l p]. destruct (simple _ _ _ _ p) as [s [q [nd sub]]].
  assert (room:incl s vs) by (intros z e;apply v;exact (footprint _ _ _ _ q _ e)).
  exists s. split;[assumption|pose proof (NoDup_incl_length nd room);lia].
Qed.

Theorem closes_all g x vs (v:covers g x vs) :
    done g (length vs+1) x=true <-> closed g x.
Proof. rewrite finished. split;[intro h;now exists (length vs+1)|apply cap;assumption]. Qed.

Lemma meet_iff g a b vs (ha:covers g a vs) (hb:covers g b vs) :
   existsb (fun i=>existsb (Nat.eqb i) (seen g (length vs+1) b))
     (seen g (length vs+1) a)=true <-> meeting g a b.
Proof.
  rewrite existsb_exists. split.
  - intros [x [p q]]. apply existsb_exists in q. destruct q as [y [m e]].
    apply Nat.eqb_eq in e. subst y. exists x. split.
    + exact (proj1 (reaches_all _ _ _ ha _) p).
    + exact (proj1 (reaches_all _ _ _ hb _) m).
  - intros [x [u v]]. exists x. split;[now apply (reaches_all _ _ _ ha)|].
    apply existsb_exists. exists x. split;[now apply (reaches_all _ _ _ hb)|apply Nat.eqb_refl].
Qed.

Theorem correct g a b vs (ha:covers g a vs) (hb:covers g b vs) m r :
   solve g m a b vs=r <-> tells g m a b r.
Proof.
  pose proof (meet_iff _ _ _ _ ha hb) as meet.
  assert (all:(done g (length vs+1) a && done g (length vs+1) b)=true <-> closed g a /\ closed g b).
  { now rewrite andb_true_iff,(closes_all _ _ _ ha),(closes_all _ _ _ hb). }
  unfold solve,form,trail. cbn [fst snd].
  destruct (existsb _ _),(_ && _)%bool,m,r;cbn [tells judge] in *;intuition congruence.
Qed.
