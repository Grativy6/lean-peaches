From Stdlib Require Import Arith Bool List Lia.
Require Play Sections RunNames LineItems Shortest.
Require Import Arrows Sheet TightWalk.
Definition Form:=nat->Arc.
Definition Names:=LineItems.View.
Definition Rivals:=nat->Play.Setting.
Definition Test:=nat->bool.
Definition pick t k (f:Form)(v:Names):Report:=
 map(fun a=>f(v a))(filter(fun a=>v a <? t)(seq 0 k)).
Definition buys t k f v n (test:Test):=
 forall u, fits(pick t k f v)u->test(Sections.before u n)=true.
Definition price t f n test p:=(exists v,buys t p f v n test) /\
 forall k v,buys t k f v n test->p<=k.
Definition failure(f:Form)(b:Rivals)i x:=
 let '(l,(r,(a,c))):=f x in
 negb ((a<=?Sections.tally l r(b i)) && (Sections.tally l r(b i)<=?c)).
Definition each k p:=forallb p(seq 0 k).
Definition packet t m f (b:Rivals)n (test:Test):=
 each m(fun i=> negb(test(Sections.before(b i)n)) &&
  each m(fun j=>each t(fun x=>
   negb(failure f b i x)||negb(failure f b j x)||(i=?j)))).

Lemma eachAt k g (h:each k g=true) i (hi:i<k):g i=true.
Proof. apply(proj1(forallb_forall g (seq 0 k)) h). apply in_seq;lia. Qed.

Theorem agreement t k f b v i:
 LineItems.FitsView t k(failure f b)v i <-> fits(pick t k f v)(b i).
Proof.
 split.
 - intros ok l r a c inList. apply in_map_iff in inList.
   destruct inList as[j [e hr]]. apply filter_In in hr.
   destruct hr as[jlt xlt]. apply in_seq in jlt. apply Nat.ltb_lt in xlt.
   specialize(ok j ltac:(unfold RunNames.ltN;lia) xlt).
   change (failure f b i(v j)=false) in ok.
   unfold failure in ok. rewrite e in ok. apply negb_false_iff in ok.
   apply andb_true_iff in ok;destruct ok;split;now apply Nat.leb_le.
 - intros valid j hj hx. unfold RunNames.ltN in hj,hx.
   assert(mem:In(f(v j))(pick t k f v)).
   { apply in_map_iff. exists j. split;[reflexivity|apply filter_In].
     split;[apply in_seq;lia|now apply Nat.ltb_lt]. }
   change (failure f b i(v j)=false). unfold failure.
   destruct(f(v j))as[l [r [a c]]]. destruct(valid _ _ _ _ mem).
   apply negb_false_iff;apply andb_true_iff;split;now apply Nat.leb_le.
Qed.

Theorem away t m f b n test (h:packet t m f b n test=true):
 LineItems.Apart t m(failure f b).
Proof.
 intros i j x hi hj hx mi mj.
 pose proof(eachAt _ _ h _ hi)as first. apply andb_true_iff in first.
 pose proof(eachAt _ _ (eachAt _ _ (proj2 first) _ hj) _ hx)as e.
 change (failure f b i x=true) in mi.
 change (failure f b j x=true) in mj.
 cbv beta in e. rewrite mi,mj in e. now apply Nat.eqb_eq.
Qed.

Theorem cost t m k f b v n test
 (h:packet t m f b n test=true)(win:buys t k f v n test):m<=k.
Proof.
 apply Nat.nlt_ge. intro cheap.
 destruct(LineItems.disjoint_law t m k _ cheap (away _ _ _ _ _ _ h) v)as[i [hi g]].
 pose proof(eachAt _ _ h _ hi)as first. apply andb_true_iff in first.
 destruct first as[wrong _]. apply negb_true_iff in wrong.
 rewrite(win _ (proj1(agreement _ _ _ _ _ _)g))in wrong. discriminate.
Qed.

Theorem cashier t m f b v n test
 (h:packet t m f b n test=true)(win:buys t m f v n test):price t f n test m.
Proof. split;[now exists v|intros; eapply cost;eassumption]. Qed.

Definition mute (f:Form)x:Form:=fun j=>if j=?x then (0,(0,(0,0))) else f j.
Definition must t k f n test x:=
 forall v,buys t k f v n test->exists j,j<k /\ v j=x.
Theorem required t k f b n test x(h:packet t (S k)(mute f x)b n test=true):
 must t k f n test x.
Proof.
 intros v win. destruct(in_dec Nat.eq_dec x(map v(seq 0 k)))as[hit|skip].
 - apply in_map_iff in hit. destruct hit as[j [e hj]].
   apply in_seq in hj. exists j;split;[lia|assumption].
 - assert(weaker:buys t k(mute f x)v n test).
   { intros u ok;apply win. intros l r a c mem;apply ok.
     apply in_map_iff in mem. destruct mem as[j [eq hj]].
     assert(ne:v j<>x).
     { intro e;apply skip;apply in_map_iff;exists j. split;[exact e|].
       apply filter_In in hj;exact(proj1 hj). }
     apply in_map_iff. exists j. split;[unfold mute;apply Nat.eqb_neq in ne;
       now rewrite ne|assumption]. }
   pose proof(cost _ _ _ _ _ _ _ _ h weaker);lia.
Qed.

Definition hi a x:=x<=?a.
Definition lo a x:=a<=?x.
Definition tie a x:=x=?a.
Theorem ratio t f n a p q z
 (up:price t f n(hi a)p)(down:price t f n(lo a)q)(joint:price t f n(tie a)z):
 p<=z /\ q<=z /\ p+q<=2*z.
Proof.
 destruct joint as[[v h]_].
 assert(u:p<=z).
 { apply(proj2 up _ v);intros w fit;apply Nat.leb_le.
   specialize(h w fit). apply Nat.eqb_eq in h;lia. }
 assert(l:q<=z).
 { apply(proj2 down _ v);intros w fit;apply Nat.leb_le.
   specialize(h w fit). apply Nat.eqb_eq in h;lia. }
 lia.
Qed.
