(* A zero Wronskian forces proportionality. Use x times the derivative
   when comparing leading slots, so degree zero needs no special convention. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import NaturalOrder FirstSlope.
Open Scope Z_scope.

Definition cross (f t g u:curve) (x:Z) := t x*g x-f x*u x.

Lemma stretch_tangent f t c : tangent f t ->
   tangent (fun x=>c*f x) (fun x=>c*t x).
Proof.
  intros T x h. destruct (T x h) as [a A].
  exists (c*a). rewrite <-Z.mul_sub_distr_l,A;ring.
Qed.
Lemma minus_tangent f t g u : tangent f t -> tangent g u ->
   tangent (fun x=>f x-g x) (fun x=>t x-u x).
Proof.
  intros T U x h. destruct (T x h) as [a A]. destruct (U x h) as [b B].
  exists (a-b).
  replace (f (x+h)-g (x+h)-(f x-g x)) with ((f (x+h)-f x)-(g (x+h)-g x)) by ring.
  rewrite A,B;ring.
Qed.
Lemma weighted d a f t : shape d a f -> tangent f t ->
   shape d (Z.of_nat d*a) (fun x=>x*t x).
Proof.
  intros H T. pose proof (derivative _ _ _ _ H T) as G.
  destruct d.
  - intro x. rewrite (G x). change (x*0=0). ring.
  - replace (S d-1)%nat with d in G by lia.
    apply (horner _ _ _ _ 0 G);intro;ring.
Qed.
Lemma equal_degree d r f t g u : degree d f -> degree r g -> tangent f t -> tangent g u ->
   (forall x,cross f t g u x=0) -> d=r.
Proof.
  intros [a [A F]] [b [B G]] T U W.
  pose proof (times _ _ _ _ _ _ (weighted _ _ _ _ F T) G) as L.
  pose proof (times _ _ _ _ _ _ F (weighted _ _ _ _ G U)) as R.
  assert (H:forall x,f x*(x*u x)=x*t x*g x).
  { intro x. specialize (W x). unfold cross in W.
    replace (x*t x*g x) with (x*(t x*g x)) by ring.
    replace (t x*g x) with (f x*u x) by lia. ring. }
  pose proof (slot_unique _ _ _ _ L (like _ _ _ _ R H)) as E.
  assert (J:Z.of_nat d=Z.of_nat r).
  { apply (proj1 (Z.mul_cancel_r _ _ (a*b) ltac:(nia))).
    replace (Z.of_nat d*(a*b)) with (Z.of_nat d*a*b) by ring;rewrite E;ring. }
  lia.
Qed.
Lemma proportional d f t g u : within d f -> within d g ->
   tangent f t -> tangent g u -> (exists x,g x<>0) ->
   (forall x,cross f t g u x=0) ->
   exists a b,b<>0 /\ forall x,b*f x=a*g x.
Proof.
  intros F G T U [z Z0] W.
  destruct (classify _ _ G) as [Y|[r [_ [b [B V]]]]];[contradiction (Z0 (Y z))|].
  destruct (classify _ _ F) as [X|[j [_ [a [A H]]]]].
  { exists 0,1;split;[lia|]. intro x;rewrite X;ring. }
  assert (J:j=r) by (apply (equal_degree _ _ _ _ _ _ (ex_intro _ a (conj A H))
      (ex_intro _ b (conj B V)) T U W)).
  subst j. exists a,b;split;[assumption|].
  destruct r as [|r].
  - intro x;rewrite (H x),(V x);ring.
  - set (w:=fun x=>b*f x-a*g x).
    pose proof (combine _ _ _ _ _ (stretch _ _ _ b H) (stretch _ _ _ (-a) V)) as P.
    replace (b*a+ -a*b) with 0 in P by ring.
    assert (L:shape (S r) 0 w) by (eapply like;[exact P|intro;unfold w;ring]).
    destruct (classify _ _ (shrink _ _ L)) as [M|[i [I D]]].
    + intro x. specialize (M x). unfold w in M;lia.
    + pose proof (minus_tangent _ _ _ _ (stretch_tangent _ _ b T) (stretch_tangent _ _ a U)) as T0.
      assert (Q:forall x,cross w (fun y=>b*t y-a*u y) g u x=0).
      { intro x. unfold cross,w. replace ((b*t x-a*u x)*g x-(b*f x-a*g x)*u x)
          with (b*cross f t g u x) by (unfold cross;ring). rewrite W;ring. }
      pose proof (equal_degree _ _ _ _ _ _ D (ex_intro _ b (conj B V)) T0 U Q). lia.
Qed.

Lemma bill d f t g u : within d f -> within d g -> tangent f t -> tangent g u ->
    within (d+d) (cross f t g u).
Proof.
  intros [a F] [b G] T U.
  destruct (tiny (d-1) d t ltac:(lia) (ex_intro _ (Z.of_nat d*a) (derivative _ _ _ _ F T))) as [p P].
  destruct (tiny (d-1) d u ltac:(lia) (ex_intro _ (Z.of_nat d*b) (derivative _ _ _ _ G U))) as [q Q].
  pose proof (combine _ _ _ _ _ (times _ _ _ _ _ _ P G)
    (stretch _ _ _ (-1) (times _ _ _ _ _ _ F Q))) as C.
  eexists;eapply like;[exact C|intro;unfold cross;ring].
Qed.
Lemma remove x f t g u a :
  cross f t g u x=(t x+a*u x)*g x-(f x+a*g x)*u x.
Proof. unfold cross;ring. Qed.
