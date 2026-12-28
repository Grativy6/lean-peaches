From Stdlib Require Import Reals List Permutation Lra Lia.
Require Import SixSamples Exchange FivePoints SixthPoint ManyChoices Floor720.
Import ListNotations.
Open Scope nat_scope.

Section Reorder.
Context {X:Type}.
Fixpoint insertOne (x:X) (ys:list X) : list (list X) :=
  match ys with
  | [] => [[x]]
  | y::ys => (x::y::ys)::map (cons y) (insertOne x ys)
  end.
Fixpoint orders (xs:list X) : list (list X) :=
  match xs with
  | [] => [[]]
  | x::tail => flat_map (insertOne x) (orders tail)
  end.

Lemma insert_size (x:X) (ys:list X) : length (insertOne x ys) = S (length ys).
Proof. induction ys; simpl. reflexivity. rewrite length_map,IHys. reflexivity. Qed.

Lemma insert_perm (x:X) (ys w:list X) : In w (insertOne x ys) -> Permutation w (x::ys).
Proof.
  revert w. induction ys as [|a t ih];intros w h.
  - destruct h as [<-|[]]. apply Permutation_refl.
  - destruct h as [<-|h]. apply Permutation_refl.
    apply in_map_iff in h. destruct h as [v [<- r]].
    eapply Permutation_trans. apply perm_skip. exact (ih v r). apply perm_swap.
Qed.

Lemma insert_complete (x:X) (a b:list X) : In (a++x::b) (insertOne x (a++b)).
Proof.
  induction a as [|z t ih]. destruct b;simpl;auto.
  cbn [app insertOne]. right. apply in_map. exact ih.
Qed.

Lemma all_perm (l w:list X) : In w (orders l) <-> Permutation w l.
Proof.
  revert w. induction l as [|z t ih];intros w;split;intro h.
  - destruct h as [<-|[]]. apply Permutation_refl.
  - apply Permutation_sym,Permutation_nil in h. subst;left;reflexivity.
  - apply in_flat_map in h. destruct h as [v [a b]]. apply ih in a.
    eapply Permutation_trans. exact (insert_perm z v w b). apply perm_skip. exact a.
  - destruct (Permutation_vs_cons_inv h) as [a [b eq]]. subst w.
    apply in_flat_map. exists (a++b). split.
    + apply ih. apply (Permutation_cons_inv (a:=z)).
      eapply Permutation_trans. apply Permutation_middle. exact h.
    + apply insert_complete.
Qed.

Lemma order_size (l:list X) : length (orders l)=factorial (length l).
Proof.
  induction l as [|x t ih]. reflexivity.
  assert (step:forall ws:list (list X), (forall w, In w ws -> length w=length t) ->
    length (flat_map (insertOne x) ws) = S (length t)*length ws).
  { intros ws. induction ws as [|a b h];intros ok. simpl;lia.
    cbn [flat_map]. rewrite length_app,insert_size,(ok a (or_introl eq_refl)).
    rewrite h. simpl;lia. intros w g. exact (ok w (or_intror g)). }
  change (length (flat_map (insertOne x) (orders t))=S(length t)*factorial(length t)).
  rewrite step. rewrite ih. reflexivity. intros w g.
  apply Permutation_length. exact (proj1 (all_perm t w) g).
Qed.

Theorem essential_law {w:list X}
    (h:forall l x r,w=l++x::r -> ~In x (l++r)) : NoDup w.
Proof.
  induction w as [|x xs ih]. constructor.
  constructor. exact (h [] x xs eq_refl). apply ih.
  intros l y r e m. apply (h (x::l) y r). simpl. rewrite e. reflexivity. right;exact m.
Qed.
End Reorder.

Local Abbreviation Point := (Pt R).
Local Abbreviation Curve := (Poly R).
Local Abbreviation atP := (SixSamples.atP R Rplus Rmult).
Theorem five_list (w:list Point) (h:length w=5) :
  exists q:Curve, ~Vanishes q /\ forall p, In p w -> atP q p=0%R.
Proof.
 destruct w as [|a [|b [|c [|d [|e [|f t]]]]]];try discriminate.
 destruct (five_law a b c d e) as [q [nz [A [B [C [D E]]]]]].
 exists q. split;[assumption|]. intros p [<-|[<-|[<-|[<-|[<-|[]]]]]];assumption.
Qed.

Theorem no_repeat (w:list Point) (h:length w=6) (miss:NoFit w) : NoDup w.
Proof.
  apply essential_law. intros l x r e mem. subst w.
  assert (k:length (l++r)=5) by (rewrite length_app in *;simpl in *;lia).
  destruct (five_list _ k) as [q [nz ok]]. apply nz. apply miss.
  intros z t. apply in_app_iff in t. apply ok. destruct t as [a|[<-|a]].
  - apply in_app_iff. left;assumption.
  - assumption.
  - apply in_app_iff. right;assumption.
Qed.

Theorem samples_used (w:list Point) (s:list (Point->Prop)) (pts:list Point)
    (hs:forall f, In f s -> forall x, f x -> In x pts)
    (h:Forall2 (fun f x => f x) s w) : incl w pts.
Proof.
 induction h. intros _ [].
 intros z [<-|m]. exact (hs x (or_introl eq_refl) _ H).
 exact (IHh (fun f k=>hs f (or_intror k)) z m).
Qed.

Theorem upper_law (slots:list (Point->Prop)) (pts:list Point) (n:nat)
    (size:length slots=6) (k:length pts=6) (hs:forall s, In s slots -> forall x, s x -> In x pts)
    (g:Many n (Win slots)):n<=720.
Proof.
  destruct g as [ws [nd [len win]]].
  assert (sub:incl ws (orders pts)).
  { intros w m. destruct (win w m) as [rel miss].
    pose proof (Forall2_length rel) as l. apply all_perm.
    apply NoDup_Permutation_bis. exact (no_repeat w (ltac:(lia)) miss).
    lia. exact (samples_used _ _ pts hs rel). }
  pose proof (NoDup_incl_length nd sub) as z.
  rewrite order_size,k,len in z. exact z.
Qed.

Theorem sharp_law (s:Point->Prop) (s0:Stencil s):
  Many 720 (Win [s;s;s;s;s;s]) /\ forall n, Many n (Win [s;s;s;s;s;s]) -> n<=720.
Proof.
  split.
  - apply lower_law. reflexivity. intros z m. simpl in m. intuition subst;assumption.
  - destruct s0 as [p [h [pos same]]]. intros n g.
    refine (upper_law [s;s;s;s;s;s] [p;xp R Rplus p h;xm R Rminus p h;yp R Rplus p h;ym R Rminus p h;diag R Rplus p h] n eq_refl eq_refl _ g).
    intros f m u q. simpl in m. assert (s=f) by tauto. subst f. apply same in q.
    simpl. unfold Sample in q. intuition congruence.
Qed.
