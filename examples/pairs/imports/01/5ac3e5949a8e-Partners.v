(* Work with polynomial equivalence modulo a monic relation. The
   canonical lemma permits a single nonzero integer multiplier. *)
From Stdlib Require Import ZArith Arith List Lia.
Require LocalExclusion.
Require Import LiftBits WordRows LocalSamples LiftRoots Denominators IntegerForms Canonical53.
Import ListNotations.
Open Scope Z_scope.

Definition binary f p := exists y t,pair f p y t.
Definition family f (n:nat) (p:nat->pol) := forall j,(j<n)%nat -> binary f (p j).
Definition columns (p:nat->pol) z : vec := fun i=>val (p i) z.
Definition rel (m a b:Z) := (m|a-b).

Lemma identity m a : rel m a a.
Proof. unfold rel. rewrite Z.sub_diag. apply Z.divide_0_r. Qed.
Lemma reverse m a b : rel m a b -> rel m b a.
Proof. intros [t h]. exists (-t);nia. Qed.
Lemma step_rel m a b c : rel m a b -> rel m b c -> rel m a c.
Proof. intros [t h] [u g]. exists (t+u);nia. Qed.
Lemma addition m a b c d : rel m a b -> rel m c d -> rel m (a+c) (b+d).
Proof. intros [t h] [u g]. exists (t+u);nia. Qed.
Lemma subtract m a b c d : rel m a b -> rel m c d -> rel m (a-c) (b-d).
Proof. intros [t h] [u g]. exists (t-u);nia. Qed.
Lemma product m a b c d : rel m a b -> rel m c d -> rel m (a*c) (b*d).
Proof.
  intros [r e] [s f]. exists (r*c+s*b).
  replace (a*c-b*d) with ((a-b)*c+(c-d)*b) by ring. rewrite e,f. ring.
Qed.
Lemma raised m a b t (pos:0<=t) (eq:rel m a b) : rel m (a^t) (b^t).
Proof.
  revert t pos. apply ind0;[apply identity|].
  intros j l u. rewrite !Z.pow_add_r by lia. rewrite !Z.pow_1_r. now apply product.
Qed.

Lemma install f u v t c (pos:(0<length f)%nat) (big:0<=t) (clear:0<c)
    (id:forall z, rel (val (mon f) z) (c*(val u z*val v z)) (c*2^t)) :
    pair f u v t.
Proof.
  split;[exact big|]. apply canonical;[assumption|].
  exists c;split;[assumption|]. intro z. rewrite ev_mul,ev_const,Z.mul_sub_distr_l. apply id.
Qed.

Lemma by_table f u v t (eq:red f (mulp u v)=red f [2^t]) (pos:0<=t) : binary f u.
Proof. exists v,t;split;assumption. Qed.
Lemma exact_div f n z :
    rel (val f z) ((n-z)*val (fall f n) z) (val f n).
Proof.
  rewrite at_point,<-difference. exists (-1);ring.
Qed.
Lemma mod_value f a z (pos:(0<length f)%nat) :
    rel (val (mon f) z) (val (red f a) z) (val a z).
Proof. apply reduced,pos. Qed.
Lemma checked f p q (pos:(0<length f)%nat) (eq:red f p=red f q) z :
    rel (val (mon f) z) (val p z) (val q z).
Proof. now apply from_reduction. Qed.

Definition agree_at f n (p q:vec) := forall i,(i<n)%nat ->rel f (p i) (q i).
Lemma product_at f n p q x (agree:agree_at f n p q) (ok:valid n x) :
    rel f (word n p x) (word n q x).
Proof.
  unfold word. induction n as [|n ih];cbn [prod];[apply identity|].
  apply product.
  - apply ih;intros j lt;[apply agree|apply ok];lia.
  - apply raised;[apply ok|apply agree];lia.
Qed.

(* The first k coefficients of each monic polynomial. *)
Definition lo4 : pol := [24;14;11;-2].
Definition lo6 : pol := [720;444;304;-75;55;-9].
Definition lo8 : pol := [40320;25584;15980;-4340;3969;-1064;210;-20].
Definition same_word f m (p:nat->pol) (x y:vec) :=
   forall z, rel (val (mon f) z) (word m (columns p z) x) (word m (columns p z) y).
Definition depends f m p := LocalExclusion.repeated m (same_word f m p).
Definition collision f m := forall p,family f m p -> depends f m p.

Lemma read_word f h m p (x y:vec) (a:valid m x) (b:valid m y)
    (eq:same_word f m p x y) z (zero:(2^h|val (mon f) z)) (w:vec)
    (pin:agree_at (2^h) m w (columns p z)) :
    same h (word m w x) (word m w y).
Proof.
  eapply (step_rel _ _ _ _ (product_at _ _ _ _ _ pin a)).
  eapply step_rel;[|apply reverse;exact (product_at _ _ _ _ _ pin b)].
  unfold rel. eapply Z.divide_trans;[exact zero|exact (eq z)].
Qed.
