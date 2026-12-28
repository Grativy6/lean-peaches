(* The same seven-step odd walk also encodes a loop and a triangle.
   A center meets every step. Three colors cannot work. *)
From Stdlib Require Import List Bool Arith PeanoNat Lia.
Require Import SignalTable ExchangeRule Hint Lost Repeater.
Import ListNotations.

Definition site := (bool*nat)%type.
Definition paint (f:Tag) (x:site) := f (fst x) (snd x).
Definition key (h:Hint) p (x:point) : site := (h (fst x),snd x mod p).
Definition arcs (h:Hint) p :=
  map (fun w=> (key h p (fst w),key h p (snd w))) wires ++
  map (fun i=> ((h 14,i),(h 46,1 mod p))) (seq 0 p).
Lemma apart h p f x y :
   answers hidden (use h f) -> repeats p f -> 0<p ->
   In (x,y) (arcs h p) -> paint f x<>paint f y.
Proof.
  intros T R P E. unfold arcs in E. apply in_app_iff in E as [E|E].
  - apply in_map_iff in E as [[[k i] [l j]] [A B]]. injection A as A C. subst x y.
    pose proof (need _ _ _ _ _ _ T B eq_refl) as N. unfold use in N.
    rewrite (by_mod _ _ P R (h k) i), (by_mod _ _ P R (h l) j) in N. exact N.
  - apply in_map_iff in E as [i [A _]]. injection A as A C. subst x y.
    pose proof (ban _ _ _ T R P i) as F. rewrite (by_mod _ _ P R (h 46) 1) in F. exact F.
Qed.
Definition eqSite (x y:site) : {x=y}+{x<>y}.
Proof. decide equality;auto using Bool.bool_dec,Nat.eq_dec. Defined.
Definition eqArc (x y:site*site) : {x=y}+{x<>y}.
Proof. decide equality;apply eqSite. Defined.
Definition adjacent h p x y :=
  if in_dec eqArc (x,y) (arcs h p) then true else
  if in_dec eqArc (y,x) (arcs h p) then true else false.
Definition test7 h p (row:list site) :=
 match row with
 | [o;a;b;c;d;e;f;g]=>
   let e2:=adjacent h p in
   (e2 o a && e2 o b && e2 o c && e2 o d && e2 o e && e2 o f && e2 o g &&
    e2 a b && e2 b c && e2 c d && e2 d e && e2 e f && e2 f g && e2 g a)%bool
 | _=>false
 end.
Definition patterns (s:bool) :=
 if s then
  [[(true,0);(true,0);(true,0);(true,0);(true,0);(true,0);(true,0);(true,0)];
   [(false,1);(false,1);(false,1);(false,1);(false,1);(false,1);(false,1);(false,1)];
   [(false,0);(false,0);(false,0);(false,0);(false,0);(false,0);(false,0);(false,0)];
   [(false,2);(false,2);(false,2);(false,2);(false,2);(false,2);(false,2);(false,2)];
   [(false,1);(true,0);(true,1);(true,0);(true,1);(true,0);(true,1);(true,2)];
   [(false,0);(false,2);(false,3);(false,2);(false,3);(false,2);(false,3);(false,5)];
   [(false,0);(false,1);(true,0);(false,1);(true,0);(false,1);(true,0);(true,6)]]
 else
  [[(true,0);(true,0);(true,0);(true,0);(true,0);(true,0);(true,0);(true,0)];
   [(false,1);(false,1);(false,1);(false,1);(false,1);(false,1);(false,1);(false,1)];
   [(false,0);(false,1);(false,2);(false,1);(false,2);(false,1);(false,2);(true,0)];
   [(false,1);(false,2);(true,2);(false,2);(true,2);(false,2);(true,2);(true,3)];
   [(false,1);(false,2);(true,0);(false,2);(true,0);(false,2);(true,0);(true,1)];
   [(false,0);(false,1);(true,0);(false,1);(true,0);(false,1);(true,0);(true,1)];
   [(false,1);(true,0);(true,1);(true,2);(true,3);(true,4);(true,5);(true,6)]].
Definition trial s p := test7 (form s false false) p (nth (p-1) (patterns s) []).
Lemma valid s p : 0<p -> p<8 -> trial s p=true.
Proof.
  intros H L. destruct p as [|p];[lia|].
  do 7 (destruct p as [|p];[destruct s;vm_compute;reflexivity|]). lia.
Qed.

Lemma gap h p f :
   answers hidden (use h f) -> repeats p f -> 0<p ->
   forall x y,adjacent h p x y=true -> paint f x<>paint f y.
Proof.
  intros A R P x y. unfold adjacent. destruct in_dec as [E|E].
  - intros _. exact (apart _ _ _ _ _ A R P E).
  - destruct in_dec as [F|F];[intro;apply not_eq_sym, (apart _ _ _ _ _ A R P F)|easy].
Qed.
Lemma forced_return x y z u : x<3 -> y<3 -> z<3 -> u<3 ->
  x<>y -> x<>z -> x<>u -> y<>z -> z<>u -> y=u.
Proof. lia. Qed.

Lemma impossible h p v row :
   answers hidden (use h v) -> repeats p v -> 0<p -> bounded 3 v ->
   test7 h p row=true -> False.
Proof.
  intros T R P L W.
  destruct row as [|o [|a [|b [|c [|d [|e [|f [|g [|x xs]]]]]]]]];try discriminate.
  cbn [test7] in W. repeat rewrite Bool.andb_true_iff in W.
  assert (B : forall i,paint v i<3) by (intros [i j];apply L).
  pose proof (gap _ _ _ T R P) as A.
  destruct W as [[[[[[[[[[[[[Oa Ob] Oc] Od] Oe] Of'] Og] ab] bc] cd] de] ef] fg] ga].
  assert (H : forall i j k,adjacent h p o i=true -> adjacent h p o j=true ->
           adjacent h p o k=true -> adjacent h p i j=true -> adjacent h p j k=true ->
           paint v i=paint v k).
  { intros i j k I J K U V.
    exact (forced_return _ _ _ _ (B o) (B i) (B j) (B k)
      (A _ _ I) (A _ _ J) (A _ _ K) (A _ _ U) (A _ _ V)). }
  apply (A _ _ ga). symmetry.
  exact (eq_trans (H _ _ _ Oa Ob Oc ab bc)
    (eq_trans (H _ _ _ Oc Od Oe cd de) (H _ _ _ Oe Of' Og ef fg))).
Qed.

Lemma push u h m p : clock u h m p -> clock u (shape h) m p.
Proof.
  intros [f [L [[g G] R]]]. exists (change h f). split;[apply same_size;easy|].
  split;[|apply same_period;easy]. exists g. intros k K b j.
  unfold use,change. rewrite (repr _ _ K). unfold whereAt.
  assert (X : xorb (xorb (h k) (h 11)) (h 11)=h k) by (destruct (h k),(h 11);easy).
  rewrite X. exact (G k K b j).
Qed.
Theorem least h p : clock hidden h 3 p -> 0<p -> 8<=p.
Proof.
  intros C P. destruct (le_dec 8 p);[easy|].
  destruct (forced _ _ _ C P) as [A [_ E]].
  pose proof (valid (whereAt h 27) p P ltac:(lia)) as V. unfold trial in V.
  pose proof (push _ _ _ _ C) as S. rewrite (cheap_shape _ (conj A (E eq_refl))) in S.
  destruct S as [v [L [T R]]]. exfalso. exact (impossible _ _ _ _ T R P L V).
Qed.
