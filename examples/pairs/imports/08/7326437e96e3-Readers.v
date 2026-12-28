From Stdlib Require Import Bool Setoid.

Record Game := {
  world : Type;
  observer : Type;
  data : Type;
  see : world -> observer -> data;
  ask : world -> observer -> bool
}.
Definition code G := world G -> bool.
Definition bank G := code G -> Prop.
Definition decoder G := observer G -> data G -> bool -> Prop.
Definition edge G x y := exists o, see G x o = see G y o /\ ask G x o <> ask G y o.
Inductive path G : world G -> world G -> Prop :=
| stay : forall x, path G x x
| hop : forall x y z, edge G x y -> path G y z -> path G x z.
Definition active G x := exists y, edge G x y.
Definition serves G (d:decoder G) (f:code G) :=
  forall x o, d o (see G x o) (f x) <-> ask G x o = true.
Definition sufficient G f := exists d, serves G d f.
Definition proper G (f:code G) := forall x y, edge G x y -> f x <> f y.
Definition changes G (r b:code G) :=
  forall x y, path G x y -> xorb (r x) (b x) = xorb (r y) (b y).
Definition agrees G (f g:code G) := forall x,active G x -> f x=g x.
Definition sound G (s:bank G) := forall f,s f -> sufficient G f.
Definition common G (s:bank G) := exists d,forall f,s f -> serves G d f.
Definition routed G (s:bank G) (k:code G -> nat) :=
  exists d:nat -> decoder G,forall f,s f -> serves G (d (k f)) f.
Definition selects G (s:bank G) (k:code G -> nat) :=
  forall f g,s f -> s g -> k f=k g -> agrees G f g.

Section Results.
Variable G : Game.
Lemma reverse x y : edge G x y -> edge G y x.
Proof. intros [o [h w]]. exists o. split; congruence. Qed.

Lemma separate d f g (a:serves G d f) (b:serves G d g) x y :
    edge G x y -> f x <> g y.
Proof.
 intros [o [u v]] eq. specialize (a x o). specialize (b y o).
 rewrite u, eq in a. destruct (ask G x o), (ask G y o); intuition discriminate.
Qed.

Lemma proper_iff f : sufficient G f <-> proper G f.
Proof.
 split.
 - intros [d u]. exact (separate d f f u u).
 - intro h. exists (fun o t b => exists y, see G y o=t /\ f y=b /\ ask G y o=true).
   intros x o. split.
   + intros [y [e [k p]]]. destruct (ask G x o) eqn:q; auto.
     exfalso. apply (h y x); [exists o; split; congruence|assumption].
   + intro p. exists x. auto.
Qed.

Lemma lock d f g (a:serves G d f) (b:serves G d g) : agrees G f g.
Proof.
 intros x [y c]. pose proof (separate d f f a a x y c).
 pose proof (separate d g f b a x y c).
 destruct (f x), (g x), (f y); congruence.
Qed.

Lemma mask_iff r (hr:sufficient G r) b : sufficient G b <-> changes G r b.
Proof.
 apply proper_iff in hr. rewrite proper_iff. split.
 - intros a x y p. induction p as [x|x y z h _ ih]; [reflexivity|].
   rewrite <- ih. specialize (hr x y h). specialize (a x y h).
   destruct (r x), (r y), (b x), (b y); cbn; congruence.
 - intros a x y h. specialize (hr x y h).
   specialize (a x y (hop G x y y h (stay G y))).
   destruct (r x), (r y), (b x), (b y); cbn in *; congruence.
Qed.

Lemma routed_iff s k : routed G s k <-> sound G s /\ selects G s k.
Proof.
 split.
 - intros [d u]. split.
   + intros f h. exists (d (k f)); auto.
   + intros f g a b h. specialize (u g b) as v. rewrite <- h in v.
     exact (lock _ _ _ (u f a) v).
 - intros [a e]. exists (fun i o t b =>
     exists f y, s f /\ k f=i /\ see G y o=t /\ f y=b /\ ask G y o=true).
   intros g h x o. split.
   + intros [f [y [l [m [u [v p]]]]]]. destruct (ask G x o) eqn:q; auto.
     assert (c:edge G y x) by (exists o; split; congruence).
     specialize (e f g l h m y (ex_intro _ x c)).
     exfalso. apply (proj1 (proper_iff _) (a g h) y x c). congruence.
   + intro p. exists g,x. auto.
Qed.

Lemma common_iff s : common G s <-> sound G s /\ forall f g,s f -> s g -> agrees G f g.
Proof.
 split.
 - intros [d u]. split.
   + intros f h. exists d; auto.
   + intros f g a b. exact (lock d f g (u f a) (u g b)).
 - intros [a e]. destruct (proj2 (routed_iff s (fun _=>0)) (conj a
     (fun f g h u _ => e f g h u))) as [d ok]. exists (d 0). exact ok.
Qed.

Definition generous (r:code G) : decoder G :=
  fun o t b => exists y, see G y o=t /\ (active G y -> r y=b) /\ ask G y o=true.

Lemma accepts r (h:sufficient G r) f (e:agrees G r f) : serves G (generous r) f.
Proof.
 intros x o. split.
 - intros [y [u [v p]]]. destruct (ask G x o) eqn:q; auto.
   assert (c:edge G y x) by (exists o; split; congruence).
   exfalso. apply (proj1 (proper_iff _) h y x c).
   rewrite (v (ex_intro _ x c)), (e x (ex_intro _ y (reverse _ _ c))). reflexivity.
 - intro p. exists x. split; [reflexivity|]. split; [apply e|assumption].
Qed.

Lemma largest r (h:sufficient G r) f : serves G (generous r) f <-> agrees G r f.
Proof.
 split; [apply lock with (d:=generous r); apply accepts; unfold agrees; auto|apply accepts; auto].
Qed.

Lemma maximal r (h:sufficient G r) d (rd:serves G d r) f (u:serves G d f) :
    serves G (generous r) f.
Proof. apply accepts; [assumption|exact (lock _ _ _ rd u)]. Qed.
End Results.
