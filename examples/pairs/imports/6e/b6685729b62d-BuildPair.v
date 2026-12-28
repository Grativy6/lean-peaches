(* Transport any labelled pattern and a shared shortest-distance certificate
   to worlds in Room A's graph game. *)
From Stdlib Require Import Arith List Bool Lia.
Require Import Readers Neighbour Names VisibleRows Realize.
Import ListNotations.
Definition fits D E m :=
    (forall x, E x x=false) /\ (forall x y, E x y=E y x) /\
    (forall x, m<=length (neighbours D E x)<=3) /\
    exists x,length (neighbours D E x)=m.

Lemma present D L E f o H m : link D L f ->
    2<length (names L) -> fits D E m -> sight D E o H ->
    exists g:Graph L,layout D L E g f /\ mu L g=m /\
                 forall i,dist L g (f o) (f i)=H i.
Proof.
  intros F N [J [S0 [P [u U]]]] [O [Q R]].
  assert (X:0<length (names D)).
  { pose proof (every D o);destruct (names D);[contradiction|cbn;lia]. }
  destruct (reverse_link _ _ _ F X) as [p [I A]].
  set (e:=fun a b=>E (p a) (p b)). set (h:=fun a=>H (p a)).
  assert (B:forall a b,e a b=e b a) by (unfold e;apply (fun a b=>S0 (p a) (p b))).
  assert (T:sight L e (f o) h).
  { unfold sight,h,e. rewrite I;split;[assumption|]. split;[intros;apply Q;auto|].
    intros x ne. assert (W:p x<>o) by (intro Z;specialize (A x);congruence).
    destruct (R _ W) as [y [Y V0]]. exists (f y);now rewrite I. }
  destruct (shortest_rows _ _ B _ _ T) as [d [M D0]].
  assert (G:forall x,length (neighbours L e x)=length (neighbours D E (p x))).
  { intro x;unfold neighbours. symmetry;apply (filter_size D L f _ _ F).
    intro i;unfold e;now rewrite I. }
  assert (minok:forall x,m<=length (neighbours L e x)) by (intro;rewrite G;apply P).
  assert (hit:exists x,length (neighbours L e x)=m) by (exists (f u);now rewrite G,I).
  assert (maxok:forall x,length (neighbours L e x)<=3) by (intro;rewrite G;apply P).
  exists {|adj:=e;dist:=d;mu:=m;simple:=fun i=>J (p i);sym:=B;big:=N;
           walk:=M;shortest:=D0;low:=minok;attained:=hit;cap:=maxok|}.
  split;[split;[exact F|intros;cbn;unfold e;now rewrite !I]|].
  split;[reflexivity|]. intro i;cbn.
  destruct (climbs _ _ _ _ T (f i)) as [j [Y W]].
  pose proof (D0 _ _ _ Y) as V0.
  pose proof (bounds L e _ _ _ h (proj1 (proj2 T)) (M (f o) (f i))) as V1.
  unfold h in W,V1;rewrite !I in W,V1;rewrite (I o) in V1;lia.
Qed.

Lemma pair D L (E G:V D->V D->bool) o H a b :
  length (names D)=length (names L) -> 2<length (names L) ->
  fits D E a -> fits D G b -> sight D E o H -> sight D G o H ->
  (forall i j,H i<=2 -> E i j=G i j) ->
  test D (neighbours D E) o a<>test D (neighbours D G) o b ->
  exists f g h,layout D L E g f /\ layout D L G h f /\ clash L g h.
Proof.
  intros N S0 P Q A B X Y.
  destruct (assign D L N ltac:(lia)) as [f F].
  destruct (present _ _ _ _ _ _ _ F S0 P A) as [g [T [W U]]].
  destruct (present _ _ _ _ _ _ _ F S0 Q B) as [h [R [Z V0]]].
  exists f,g,h;split;[assumption|]. split;[assumption|].
  exists (f o);split.
  - change (readAt L 2 g (f o)=readAt L 2 h (f o)).
    unfold readAt;apply map_ext;intro v;destruct (proj2 F v) as [i <-].
    rewrite U,V0. destruct (Nat.leb_spec (H i) 2) as [D0|D0];[|reflexivity].
    f_equal. f_equal. unfold near,neighbours. apply filter_ext;intro w.
    destruct (proj2 F w) as [j <-]. now rewrite (proj2 T),(proj2 R),X.
  - change (want L g (f o)<>want L h (f o)).
    unfold want;rewrite W,Z,(test_pull _ _ _ _ _ T),(test_pull _ _ _ _ _ R);assumption.
Qed.
