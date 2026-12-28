From Stdlib Require Import List Arith Lia Permutation.
Require Import Covers16 Pieces16 Good16 All16.
Import ListNotations.

Definition small xs := wins xs /\ length xs=16.
Definition lowerBound p c := forall xs,small xs -> c<=bill p xs.
Definition winner p c xs := small xs /\ bill p xs=c /\ lowerBound p c.
Definition lone p xs := winner p (bill p xs) xs /\
  forall ys,winner p (bill p xs) ys -> Permutation ys xs.
Definition distinct (p:nat->nat) :=
  (forall x,x<=65 -> 0<p x) /\ (forall x y,x<=65 -> y<=65 -> p x=p y -> x=y).

Definition a := times 4 a4.
Definition b := times 4 b4.
Definition c := times 4 c4.
Definition repeated x := eight x ++ eight x.
Definition pure := [a;b;c;relay;mirror] ++ map repeated outposts.
Definition pureFloor p v := forall xs,In xs pure -> v<=bill p xs.

Record Quote (p:nat->nat) (v:nat) : Prop := {
  priceA:v<=4*bill p a4;
  priceB:v<=4*bill p b4;
  priceC:v<=4*bill p c4;
  priceE:forall x,In x outposts -> v<=2*bill p (eight x);
  priceR:v<=bill p relay;
  priceS:v<=bill p mirror
}.

Lemma basic i j k xs : regular i j k xs -> small (pieces i j k xs).
Proof. intro g. apply listed_ok. left. exists i,j,k,xs. split;[exact g|apply Permutation_refl]. Qed.
Lemma basic_a : small a.
Proof. change (small (pieces 4 0 0 [])). apply basic;split;[intros x []|reflexivity]. Qed.
Lemma basic_b : small b.
Proof. change (small (pieces 0 4 0 [])). apply basic;split;[intros x []|reflexivity]. Qed.
Lemma basic_c : small c.
Proof. change (small (pieces 0 0 4 [])). apply basic;split;[intros x []|reflexivity]. Qed.
Lemma basic_e x : In x outposts -> small (repeated x).
Proof.
  intro h. assert (q:usable [x;x]) by (intros i [<-|[<-|[]]];assumption).
  pose proof (basic 0 0 0 [x;x] (conj q eq_refl)) as y.
  cbn [pieces clean times flat_map concat repeat app] in y. now rewrite app_nil_r in y.
Qed.
Lemma mapped {A:Type} (f:A->list nat) (l:list A) :
  (forall x,In x l->small (f x)) -> forall ys,In ys (map f l)->small ys.
Proof. intros h ys m. apply in_map_iff in m. destruct m as [x [<- p]]. exact (h x p). Qed.
Lemma grow xs t : small xs -> (forall x,In x t->small x) -> forall x,In x (xs::t)->small x.
Proof. intros a h x [<-|m];[assumption|now apply h]. Qed.
Lemma pure_small : forall xs, In xs pure -> small xs.
Proof.
  assert (r:small relay) by (apply listed_ok;right;left;apply Permutation_refl).
  assert (s:small mirror) by (apply listed_ok;right;right;apply Permutation_refl).
  exact (grow _ _ basic_a (grow _ _ basic_b (grow _ _ basic_c (grow _ _ r (grow _ _ s
    (mapped repeated outposts basic_e)))))).
Qed.
Lemma reduce_menu p v (bank:list nat) :
    (forall xs,In xs (a::b::c::relay::mirror::map repeated bank)->v<=bill p xs) ->
    v<=4*bill p a4 /\ v<=4*bill p b4 /\ v<=4*bill p c4 /\
    (forall x,In x bank->v<=2*bill p (eight x)) /\ v<=bill p relay /\ v<=bill p mirror.
Proof.
  intro l. repeat split.
  - rewrite <-cost_times. apply l;now left.
  - rewrite <-cost_times. apply l;right;now left.
  - rewrite <-cost_times. apply l;right;right;now left.
  - intros x m. assert (h:In (repeated x) (a::b::c::relay::mirror::map repeated bank)).
    { do 5 right. now apply in_map. }
    specialize (l _ h). unfold repeated in l. rewrite add in l. lia.
  - apply l;do 3 right;now left.
  - apply l;do 4 right;now left.
Qed.
Lemma quote p v : pureFloor p v -> Quote p v.
Proof.
  intro l. destruct (reduce_menu p v outposts l) as [u [w [s [x [y z]]]]].
  constructor;assumption.
Qed.

Lemma extra_bill p v : Quote p v -> forall zs, usable zs ->
  length zs*v<=2*bill (fun x=>bill p (eight x)) zs.
Proof.
  intros q zs. induction zs as [|x s ih];intro g;[cbn;lia|].
  specialize (ih (fun y m=>g y (or_intror m))).
  pose proof (priceE _ _ q x (g x (or_introl eq_refl))). cbn [length bill]. nia.
Qed.
Lemma pay_piece i a v : v<=4*a -> i*v<=4*(i*a).
Proof. nia. Qed.

Lemma quote_bounds p v : Quote p v -> lowerBound p v.
Proof.
  intros q xs ok. apply catalogue in ok.
  destruct ok as [[i [j [k [zs [[g len_] perm]]]]]|[perm|perm]];rewrite (rearrange _ _ _ perm).
  - rewrite pieces_cost. pose proof (extra_bill _ _ q zs g).
    pose proof (pay_piece i _ _ (priceA _ _ q)). pose proof (pay_piece j _ _ (priceB _ _ q)).
    pose proof (pay_piece k _ _ (priceC _ _ q)).
    pose proof (f_equal (fun n=>n*v) len_) as h. cbn beta in h. rewrite !Nat.mul_add_distr_r in h.
    nia.
  - exact (priceR _ _ q).
  - exact (priceS _ _ q).
Qed.
Theorem price p v : lowerBound p v <-> pureFloor p v.
Proof.
  split;[intros h x m;exact (h x (pure_small x m))|intro h;exact (quote_bounds p v (quote p v h))].
Qed.
