From Stdlib Require Import Arith Bool List Lia.
Require Import LastCrate Diamond Bands Skew Witnesses Decode.
Definition save d n (x:Book)(z:Batch):=code d n(length x)(fails z).
Definition read d n (y:Book)(r:Report)c:=decode d n(length y)(losses r)(gaps r)c.
Theorem bounded d n (hn:0<n)x z:save d n x z<price d n.
Proof. apply fits;unfold height;lia. Qed.

Theorem recover d n x z y r(ok:allowed d n x z y r):
 read d n y r (save d n x z)=Some(length x-length y,fails z-losses r).
Proof.
 destruct ok as[[_ [s _]] [[sz [truthful [h _]]] c]].
 destruct(totals _ _ truthful)as[g [l [u _]]].
 pose proof(proj1(kept_bounds _ _ s)).
 assert(losses r<=shown r)by(unfold shown;lia).
 unfold read;apply reader. unfold agrees,save.
 repeat split;try lia.
 replace (length y+(length x-length y))with(length x)by lia.
 replace (losses r+(fails z-losses r))with(fails z)by lia. reflexivity.
Qed.

Theorem answers d n x z y r(ok:allowed d n x z y r)j k
 (result:read d n y r(save d n x z)=Some(j,k)):
 (j=0<->x=y) /\ (0<k<->hidden z r) /\
 (losses r*n<(losses r+k)*shown r<->raised z r).
Proof.
 rewrite(recover _ _ _ _ _ _ ok)in result.
 injection result;intros;subst j k. destruct ok as[[_ [s _]] [t _]].
 destruct(kept_bounds _ _ s)as[low eq].
 pose proof(proj1(proj2(totals _ _ (proj1(proj2 t)))))as h.
 split.
 - split;[intro;apply eq;lia|intro;subst;lia].
 - split;[unfold hidden;lia|].
   replace (losses r+(fails z-losses r))with(fails z)by lia.
   exact(rate_exact _ _ _ _ t).
Qed.

Theorem sameCounts d n x z a b y r(left:allowed d n x z y r)(right:allowed d n a b y r)
 (same:save d n x z=save d n a b):length x=length a /\ fails z=fails b.
Proof.
 pose proof(recover _ _ _ _ _ _ left)as eq.
 rewrite same,(recover _ _ _ _ _ _ right)in eq.
 destruct left as[[_ [p _]] [[_ [l _]] _]].
 destruct right as[[_ [q _]] [[_ [h _]] _]].
 pose proof(kept_bounds _ _ p). pose proof(kept_bounds _ _ q).
 pose proof(totals _ _ l). pose proof(totals _ _ h). injection eq;lia.
Qed.

Theorem enough d n m (hn:0<n)(cap:price d n<=m):works d n m.
Proof.
 exists(save d n). split.
 - intros x z;pose proof(bounded d n hn x z);lia.
 - intros x z a b y r left right same. pose proof(recover _ _ _ _ _ _ left)as u.
   pose proof(answers _ _ _ _ _ _ left _ _ u)as p.
   rewrite same in u. pose proof(answers _ _ _ _ _ _ right _ _ u)as q. tauto.
Qed.
Theorem minimum d n m(hn:0<n):works d n m<->price d n<=m.
Proof. split;[intro h;exact(lower _ _ _ (forgetRate _ _ _ h))|apply enough;exact hn]. Qed.
Theorem noExtra d n m(hn:0<n):basic d n m<->works d n m.
Proof. split;[intro h;exact(enough _ _ _ hn(lower _ _ _ h))|apply forgetRate]. Qed.
