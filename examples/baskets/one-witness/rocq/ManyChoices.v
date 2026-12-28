From Stdlib Require Import List Permutation Lia Arith.
Import ListNotations.
Open Scope nat_scope.
Fixpoint factorial (n:nat):nat :=
 match n with
 | O => 1
 | S k => (S k)*factorial k
 end.

Section Branch.
Context {X:Type}.
Definition Many (n:nat) (ok:list X->Prop) :=
 exists ws:list (list X), NoDup ws /\ length ws=n /\ forall w, In w ws -> ok w.
Definition Replaceable (good:list X->Prop) (s:X->Prop) :=
 forall x xs, good (x::xs) -> exists y, s y /\ good (xs++[y]).
Definition SymmetricRows (good:list X->Prop) :=
 forall l r, Permutation l r -> good l -> good r.
Definition DistinctRows (good:list X->Prop) := forall l, good l -> NoDup l.

Theorem many_law {P Q:list X->Prop} {n:nat} (h:Many n P)
    (g:forall w, P w->Q w) : Many n Q.
Proof.
 destruct h as [ws [a [b c]]]. exists ws. split;[assumption|]. split;[assumption|].
 exact (fun w e => g w (c w e)).
Qed.

Local Lemma distinct_cons (x:X) (ys:list (list X)) (h:NoDup ys):NoDup (map (cons x) ys).
Proof.
 induction h as [|w ws f d ih];simpl. constructor.
 constructor;[|assumption].
 intro a. apply in_map_iff in a. destruct a as [v [eq m]]. inversion eq;subst;tauto.
Qed.

Theorem branches_law {n:nat} (choices:list X) (ok:list X->Prop)
    (unique:NoDup choices) (grow:forall x, In x choices -> Many n (fun w => ok (x::w))) :
    Many (length choices*n) (fun w => ok w /\ exists x, In x choices /\ exists tail, w=x::tail).
Proof.
 induction choices as [|x xs ih].
 - exists []. split;[constructor|]. simpl;tauto.
 - apply NoDup_cons_iff in unique. destruct unique as [fresh un].
   destruct (grow x (or_introl eq_refl)) as [left [d0 [l0 p0]]].
   destruct (ih un (fun z hz => grow z (or_intror hz))) as [right [d1 [l1 p1]]].
   exists (map (cons x) left++right). split.
   + apply NoDup_app. exact (distinct_cons x _ d0). exact d1.
     intros w a b. apply in_map_iff in a. destruct a as [t [<- _]].
     destruct (p1 _ b) as [_ [y [m [u e]]]]. inversion e;subst;tauto.
   + split.
     * rewrite length_app,length_map,l0,l1. simpl. lia.
     * intros w a. apply in_app_iff in a. destruct a as [a|a].
       -- apply in_map_iff in a. destruct a as [u [<- b]]. split.
          exact (p0 u b). exists x. split;[left;auto|]. exists u;reflexivity.
       -- destruct (p1 _ a) as [v [y [m [u e]]]]. split;[exact v|].
          exists y. split;[right;exact m|]. exists u. exact e.
Qed.

Theorem fill_law {good:list X->Prop} {s:X->Prop} (switch:Replaceable good s)
    (spare locked:list X) (h:good (spare++locked)):
    exists fresh:list X, length fresh=length spare /\ (forall x,In x fresh->s x) /\ good (locked++fresh).
Proof.
 revert locked h. induction spare as [|a rest ih];intros locked h.
 - exists []. rewrite app_nil_r. simpl in *. intuition.
 - destruct (switch a (rest++locked) h) as [z [mem ok]].
   rewrite <-app_assoc in ok.
   destruct (ih (locked++[z]) ok) as [f [len [live all]]].
   exists (z::f). split;[simpl;lia|]. split.
   + intros x [e|m]. subst;assumption. exact (live _ m).
   + rewrite <-app_assoc in all. exact all.
Qed.

Theorem factorial_law {good:list X->Prop} (permute:SymmetricRows good) (distinct:DistinctRows good)
    (slots:list (X->Prop)) (replace:forall s, In s slots->Replaceable good s)
    (spare fixed:list X) (len:length spare=length slots) (h:good (spare++fixed)) :
    Many (factorial (length slots))
      (fun w => Forall2 (fun f x => f x) slots w /\ good (fixed++w)).
Proof.
 revert spare fixed len h. induction slots as [|s tail ih];intros spare fixed len h.
 - destruct spare;[|discriminate]. exists [[]]. split.
   + constructor. simpl;tauto. constructor.
   + split;[reflexivity|]. intros w [e|e]. 2:contradiction.
     subst. split;[constructor|]. rewrite app_nil_r. exact h.
 - destruct (fill_law (replace s (or_introl eq_refl)) spare fixed h) as [opts [card [live ok]]].
   assert (nodup:NoDup opts) by (exact (NoDup_app_remove_l _ _ (distinct _ ok))).
   assert (count:factorial (length (s::tail))=length opts * factorial (length tail)).
   { rewrite card,len. reflexivity. }
   rewrite count. refine (many_law (branches_law opts _ nodup _) (fun _ k => proj1 k)).
   intros z hz. pose proof (live z hz) as sz.
   apply in_split in hz. destruct hz as [a [b eq]]. rewrite eq in card,ok.
   assert (plen:length (a++b)=length tail) by (rewrite length_app in *;simpl in *;lia).
   assert (k:good ((a++b)++(fixed++[z]))).
   { apply (permute _ _ (Permutation_app_comm _ _)). rewrite <-app_assoc. simpl.
     exact (permute _ _ (Permutation_app_head _ (Permutation_sym (Permutation_middle _ _ _))) ok). }
   destruct (ih (fun u m => replace u (or_intror m)) (a++b) (fixed++[z]) plen k) as [w [d [n g]]].
   exists w. split;[assumption|]. split;[assumption|]. intros row mem.
   destruct (g row mem) as [p q]. split.
   + constructor;assumption.
   + rewrite <-app_assoc in q. exact q.
Qed.
End Branch.
