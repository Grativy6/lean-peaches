From Stdlib Require Import ZArith List Bool Lia.
Require Import LiftBits WordRows LocalSamples LiftRoots Denominators IntegerForms Canonical53 Partners.
Import ListNotations.
Open Scope Z_scope.

Fixpoint equal (p q:pol) :=
  match p,q with
  | [],[]=>true
  | x::l,y::r=>Z.eqb x y && equal l r
  | _,_=>false
  end.

Lemma same_list p q (ok:equal p q=true) : p=q.
Proof.
  revert q ok. induction p as [|a p ih];intros [|b q] h;cbn [equal] in h;try discriminate;auto.
  apply Bool.andb_true_iff in h. destruct h as [m t]. now rewrite (proj1 (Z.eqb_eq _ _) m),(ih _ t).
Qed.

Definition test f u v d m :=
   (0<=?d) && equal (red f (mulp u v)) (red f [m*2^d]).

Lemma result f u v d m (pos:(0<length f)%nat) (h:test f u v d m=true) z :
    rel (val (mon f) z) (val u z*val v z) (m*2^d).
Proof.
  apply Bool.andb_true_iff in h. destruct h as [_ e].
  pose proof (checked _ _ _ pos (same_list _ _ e) z) as r.
  now rewrite ev_const,ev_mul in r.
Qed.
Lemma binary_test f u v d (h:test f u v d 1=true) : binary f u.
Proof.
  unfold test in h. rewrite Z.mul_1_l,Bool.andb_true_iff,Z.leb_le in h.
  exists v,d. split;[tauto|apply same_list;tauto].
Qed.

Definition linear (x:Z) := [x;-1].
Lemma eval_linear x z : val (linear x) z=x-z.
Proof. unfold linear. rewrite ev_cons,ev_const;ring. Qed.

Definition exact_scale (m:Z) (u:pol) := map (fun a=>a/m) u.
Definition clears (f:pol) (c:Z) (p:pol) :=
  exists y,forall z,rel (val (mon f) z) (c*val y z) (val p z).

Lemma clear_u f t n m u (pos:(0<length f)%nat)
    (div:times m (exact_scale m (red f (mulp (linear t) u)))=red f (mulp (linear t) u))
    (q:(m|n-t)) : clears f m (mulp (linear n) u).
Proof.
  destruct q as [k e]. set (r:=red f (mulp (linear t) u)) in *.
  exists (add (exact_scale m r) (times k u)). intro z.
  pose proof (reduced f (mulp (linear t) u) z pos) as eq. fold r in eq.
  pose proof (f_equal (fun p=>val p z) div) as l. cbv beta in l. rewrite at_times in l.
  rewrite ev_add,at_times,ev_mul,eval_linear. rewrite ev_mul,eval_linear in eq.
  unfold rel. replace (m*(val (exact_scale m r) z+k*val u z)-(n-z)*val u z)
    with (val r z-(t-z)*val u z) by nia. exact eq.
Qed.

Lemma clear_v f t n m v (div:(m|val v t)) (q:(m|n-t)) (high:(m|val (mon f) n)) :
    clears f m (mulp (fall (mon f) n) v).
Proof.
  destruct div as [a ea]. destruct q as [b eb]. destruct high as [c ec].
  set (D:=fall v t). set (Q:=fall (mon f) n).
  exists (minus (add (times a Q) (times b (mulp Q D))) (times c D)).
  intro z. rewrite ev_minus,ev_add,!at_times,!ev_mul.
  pose proof (difference (mon f) n z) as e. pose proof (difference v t z) as l.
  rewrite <-at_point in e,l. fold D in l. fold Q in e.
  exists (-val D z).
  replace (val v z) with (a*m-(t-z)*val D z) by lia.
  replace (val (mon f) z) with (c*m-(n-z)*val Q z) by lia.
  replace n with (b*m+t) at 1 by lia.
  ring.
Qed.

Lemma combine f p a b c (x:clears f 9 (mulp p a)) (y:clears f 5 (mulp p b))
    (w:clears f 7 (mulp p c)) :
    exists u,forall z,rel (val (mon f) z) (315*val u z) (val p z*val a z*val b z*val c z).
Proof.
  destruct x as [u x]. destruct y as [v y]. destruct w as [s w].
  exists (add (times (-1) (mulp (mulp u b) c))
       (minus (times 2 (mulp (mulp v a) c)) (times 2 (mulp (mulp s a) b)))).
  intro z. rewrite ev_add,ev_minus,!at_times,!ev_mul.
  specialize (x z). specialize (y z). specialize (w z). rewrite ev_mul in x,y,w.
  destruct x as [f1 a1]. destruct y as [f2 a2]. destruct w as [f3 a3].
  exists (-35*f1*val b z*val c z+126*f2*val a z*val c z-90*f3*val a z*val b z).
  replace ((-35*f1*val b z*val c z+126*f2*val a z*val c z-90*f3*val a z*val b z)*val (mon f) z)
    with (-35*(f1*val (mon f) z)*val b z*val c z+126*(f2*val (mon f) z)*val a z*val c z-
          90*(f3*val (mon f) z)*val a z*val b z) by ring.
  rewrite <-a1,<-a2,<-a3. ring.
Qed.
