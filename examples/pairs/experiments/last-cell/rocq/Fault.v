(* A decision game. Pool s k means that s can still afford k more wrong replies. *)
From Stdlib Require Import Arith Bool Lia.
Definition View := nat -> bool.
Definition Panel := nat -> View.
Definition Label := nat -> nat.
Definition Pool := nat -> nat -> Prop.
Definition diff (x y:bool) := if Bool.eqb x y then 0 else 1.
Definition inv (x:View) : View := fun s => negb (x s).
Definition legal (g:Panel) (x:View) := exists i,(forall s,x s=g i s) \/ (forall s,x s=inv (g i) s).
Definition see (p:Pool) (q:View) (b:bool) : Pool :=
  fun s k => p s (k+diff (q s) b).
Fixpoint Win (g:Panel) (f:Label) (n:nat) (p:Pool) : Prop :=
  match n with
  | O => forall s u,p s 0 -> p u 0 -> f s=f u
  | S m => exists q,legal g q /\ forall b,Win g f m (see p q b)
  end.
Definition start (D:nat->Prop) t : Pool := fun s k => D s /\ k<=t.

(* Use pointwise agreement for orientations. No equality of functions is required. *)
Lemma sub g f n (p r:Pool) (below:forall s k,p s k->r s k)
    (w:Win g f n r) : Win g f n p.
Proof.
  revert p r below w. induction n;intros p r below w.
  - intros x y a b. exact (w x y (below _ _ a) (below _ _ b)).
  - destruct w as [q [v w]]. exists q. split;[exact v|].
    intro b. eapply IHn;[|apply (w b)]. intros i j. apply below.
Qed.

Lemma mirror g x (h:legal g x) : legal g (inv x).
Proof.
  destruct h as [i [h|h]];exists i.
  - right. intro s. unfold inv. now rewrite (h s).
  - left. intro s. unfold inv. rewrite (h s). unfold inv. now rewrite negb_involutive.
Qed.

Lemma stop g f n (p:Pool)
   (same:forall x y a b,p x a->p y b->f x=f y) : Win g f n p.
Proof.
  revert p same. induction n;intros p same.
  - exact (fun x y=>same x y 0 0).
  - exists (g 0). split.
    + exists 0. left. auto.
    + intro b. apply IHn. intros x y a c. apply same.
Qed.

Definition Pay (p:Pool) x t i := forall k,k+i<=t->p x k.
Lemma advance p x t i (h:Pay p x t i) q b :
  Pay (see p q b) x t (i+diff (q x) b).
Proof. intros k hk. apply h. lia. Qed.
Lemma truthful p x t (h:Pay p x t 0) q : Pay (see p q (q x)) x t 0.
Proof. intros k hk. apply h. unfold diff. rewrite eqb_reflx. lia. Qed.

Lemma suffix g f n p x y (w:Win g f n p) (hx:Pay p x n 0) (hy:p y 0) : f x=f y.
Proof.
  revert p w hx hy. induction n;intros p w hx hy.
  - apply w;[apply hx;lia|exact hy].
  - destruct w as [q [_ w]]. apply (IHn _ (w (q y))).
    + intros k hk. apply hx. unfold diff. destruct (eqb _ _);lia.
    + unfold see,diff. rewrite eqb_reflx. exact hy.
Qed.

Record Fan (g:Panel)(f:Label) := {
  centre:nat; armA:nat; armB:nat; armC:nat;
  neqA:f centre<>f armA;
  neqB:f centre<>f armB;
  narrow:forall q,legal g q ->
   diff (q armA) (q centre)+diff (q armB) (q centre)+diff (q armC) (q centre)<=1
}.
Arguments centre {g f} _.
Arguments armA {g f} _.
Arguments armB {g f} _.
Arguments armC {g f} _.
Arguments narrow {g f} _.
Arguments neqA {g f} _.
Arguments neqB {g f} _.
Definition spend {g f} (s:Fan g f) (q:View) :=
  diff (q (armA s)) (q (centre s))+diff (q (armB s)) (q (centre s))+
  diff (q (armC s)) (q (centre s)).
Definition Account {g f} (s:Fan g f) (t:nat) (p:Pool) (z:nat) :=
  Pay p (centre s) t 0 /\ exists i j k,
   Pay p (armA s) t i /\ Pay p (armB s) t j /\ Pay p (armC s) t k /\
   (f (centre s)<>f (armC s) \/ t<k) /\ i+j+k=z.

Lemma bill {g f} (s:Fan g f) t p z (a:Account s t p z) (q:View) :
    Account s t (see p q (q (centre s))) (z+spend s q).
Proof.
 destruct a as [hx [i [j [k [ha [hb [hc [u h]]]]]]]].
 split;[apply truthful;exact hx|].
 eexists; eexists; eexists. split;[apply (advance _ _ _ _ ha)|].
 split;[apply (advance _ _ _ _ hb)|]. split;[apply (advance _ _ _ _ hc)|].
 split;[destruct u;[left;auto|right;lia]|unfold spend;lia].
Qed.

Lemma reserve {g f} (s:Fan g f) t n z p (w:Win g f (n+t) p)
    (a:Account s t p z) : 3*(t+1)<=z+n.
Proof.
 revert z p w a. induction n;intros z p w a.
 - change (Win g f t p) in w.
   destruct a as [hx [i [j [k [ha [hb [hc [u h]]]]]]]].
   assert (ia:t<i).
   { destruct (le_lt_dec i t);[|lia]. exfalso. apply (neqA s).
     eapply suffix;[exact w|exact hx|apply ha;lia]. }
   assert (ib:t<j).
   { destruct (le_lt_dec j t);[|lia]. exfalso. apply (neqB s).
     eapply suffix;[exact w|exact hx|apply hb;lia]. }
   assert (ic:t<k).
   { destruct u;[|lia]. destruct (le_lt_dec k t);[|lia]. exfalso. apply H.
     eapply suffix;[exact w|exact hx|apply hc;lia]. }
   lia.
 - destruct w as [q [hq w]].
   pose proof (IHn _ _ (w _) (bill _ _ _ _ a q)).
   pose proof (narrow s q hq). unfold spend in *. lia.
Qed.

Lemma fork {g f} (s u:Fan g f) (apart:f (centre s)<>f (centre u))
    (miss:forall q,legal g q->q (centre s)<>q (centre u)-> spend s q=0 \/ spend u q=0)
    t n z v p (a:Account s t p z) (b:Account u t p v)
    (left:z+n<=3*(t+1)) (right:v+n<=3*(t+1)) : ~Win g f (n+t) p.
Proof.
 revert z v p a b left right. induction n;intros z v p a b left right w.
 - apply apart. eapply suffix;[exact w|exact (proj1 a)|apply (proj1 b);lia].
 - destruct w as [q [hq w]].
   pose proof (bill _ _ _ _ a q) as A. pose proof (bill _ _ _ _ b q) as B.
   destruct (Bool.bool_dec (q (centre s)) (q (centre u))) as [e|e].
   + pose proof (narrow s q hq). pose proof (narrow u q hq).
     rewrite <-e in B. apply (IHn _ _ _ A B); [unfold spend;lia|unfold spend;lia|apply w].
   + destruct (miss q hq e) as [d|d].
     * pose proof (reserve _ t n _ _ (w _) A). lia.
     * pose proof (reserve _ t n _ _ (w _) B). lia.
Qed.
