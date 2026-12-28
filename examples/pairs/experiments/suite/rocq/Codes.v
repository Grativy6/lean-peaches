From Stdlib Require Import Arith Lia Bool List.
Require Import FirstOffer TwoTurns.
Import ListNotations.

Fixpoint digit (v j:nat):bool:=match j with
 | 0=>Nat.eqb(v mod 2)1 | S k=>digit(v/2)k end.
Fixpoint bits n (f:nat->bool) := match n with
 | 0=>0 | S k=>(if f 0 then 1 else 0)+2*bits k(fun j=>f(S j)) end.
Lemma half v:v mod 2+2*(v/2)=v /\ v mod 2<2.
Proof. pose proof(Nat.div_mod v 2 ltac:(lia)). pose proof(Nat.mod_upper_bound v 2 ltac:(lia)). lia. Qed.
Theorem size_bits n f:bits n f<2^n.
Proof.
 revert f. induction n as [|n ih];intro f;[cbn;lia|].
 specialize(ih (fun j=>f(S j))). cbn [bits Nat.pow]. destruct(f 0);lia.
Qed.
Theorem bit_eq n f j (hj:j<n): digit(bits n f)j=f j.
Proof.
 revert f j hj. induction n as [|n ih];intros f j hj;[lia|].
 cbn [bits]. set (v:=bits n (fun j=>f(S j))).
 pose proof(half((if f 0 then 1 else 0)+2*v))as h.
 destruct j as [|j];cbn [digit].
 - destruct(f 0);[apply Nat.eqb_eq|apply Nat.eqb_neq];lia.
 - replace (((if f 0 then 1 else 0)+2*v)/2) with v by (destruct(f 0);lia).
   exact (ih (fun k=>f(S k))j ltac:(lia)).
Qed.
Theorem word_eq n v f (small:v<2^n)(h:forall j,j<n->f j=digit v j):bits n f=v.
Proof.
 revert v f small h. induction n as [|n ih];intros v f small h;[cbn in *;lia|].
 cbn [Nat.pow]in small. pose proof(half v)as u.
 pose proof(ih(v/2)(fun j=>f(S j))ltac:(lia)ltac:(intros j hj;exact(h(S j)ltac:(lia))))as tail.
 cbn [bits]. rewrite tail,(h 0 ltac:(lia)). cbn [digit].
 destruct(Nat.eqb_spec(v mod 2)1);lia.
Qed.
Theorem bits_same n f g (h:forall i,i<n->f i=g i):bits n f=bits n g.
Proof.
 apply word_eq;[apply size_bits|]. intros i hi. rewrite (h i hi). symmetry. now apply bit_eq.
Qed.

Definition B n:=2^(n-1).
Definition price n:=1+B n*n.
Definition expandID i j:=if j<?i then j else S j.
Definition place i j:=if j<?i then j else j-1.
Definition flags h i j:=if in_dec Nat.eq_dec(expandID i j)h then true else false.
Definition encode n h:=match h with
 | []=>0 | i::_=>S(B n*i+bits(n-1)(flags h i)) end.
Definition earlier n i v:=
 filter(fun j=>negb(Nat.eqb j i)&&digit v(place i j))(seq 0 n).
Definition decode n q:=match q with
 | 0=>[] | S x=>(x/B n)::earlier n (x/B n)(x mod B n) end.

Lemma positive n:0<B n.
Proof. unfold B. pose proof(Nat.pow_nonzero 2(n-1)ltac:(lia)). lia. Qed.
Lemma move n i j (hi:i<n)(hj:j<n-1):
 expandID i j<n /\ expandID i j<>i /\ place i(expandID i j)=j.
Proof.
 unfold place,expandID. destruct(Nat.ltb_spec0 j i);[destruct(Nat.ltb_spec0 j i);lia|].
 destruct(Nat.ltb_spec0 (S j)i);lia.
Qed.
Lemma back n i j (hi:i<n)(hj:j<n)(ne:j<>i):
 place i j<n-1 /\ expandID i(place i j)=j.
Proof.
 unfold place,expandID. destruct(Nat.ltb_spec0 j i);[destruct(Nat.ltb_spec0 j i);lia|].
 destruct(Nat.ltb_spec0 (j-1)i);lia.
Qed.
Lemma membership n i v j:
 In j (earlier n i v)<->j<n /\ j<>i /\ digit v(place i j)=true.
Proof.
 unfold earlier. rewrite filter_In,in_seq,andb_true_iff,negb_true_iff,Nat.eqb_neq.
 intuition lia.
Qed.
Theorem fits_code n h (vh:valid n h):encode n h<price n.
Proof.
 destruct h as [|i t];unfold price;cbn [encode];[lia|].
 specialize(vh i(or_introl eq_refl)).
 pose proof (size_bits(n-1)(flags(i::t)i)). unfold B. nia.
Qed.
Lemma loc n x (h:S x<price n):x/B n<n.
Proof.
 unfold price in h. pose proof(positive n).
 pose proof(Nat.div_mod x(B n)ltac:(lia)). nia.
Qed.
Theorem word_valid n q (h:q<price n):valid n(decode n q) /\ allowed(decode n q).
Proof.
 destruct q as [|x];[split;[intros i bad;contradiction|exact I]|].
 cbn [decode]. split.
 - apply valid_cons;[now apply loc|]. intros i mem. apply membership in mem. tauto.
 - apply simple_allowed. constructor.
   + rewrite membership. tauto.
   + apply NoDup_filter. apply seq_NoDup.
Qed.
Theorem decode_code n h (v:valid n h):same n(decode n(encode n h))h.
Proof.
 destruct h as [|i t];[split;intros;reflexivity|].
 specialize(v i(or_introl eq_refl)). cbn [encode decode].
 set (s:=bits (n-1)(flags(i::t)i)).
 assert(small:s<B n)by apply size_bits. pose proof(positive n)as pos.
 set (x:=B n*i+s).
 pose proof(Nat.div_mod x(B n)ltac:(lia))as div.
 pose proof(Nat.mod_upper_bound x(B n)ltac:(lia))as rem.
 assert(x/B n=i).
 { assert(x=B n*i+s)by reflexivity. nia. }
 assert(x mod B n=s)by(unfold x in *;nia).
 rewrite H,H0. split;[reflexivity|]. intros j hj.
 destruct (Nat.eq_dec j i)as [->|ne];[cbn;tauto|].
 destruct(back n i j v hj ne)as [short inv].
 cbn [In]. rewrite membership. unfold s. rewrite bit_eq by exact short.
 unfold flags. rewrite inv. destruct(in_dec Nat.eq_dec j(i::t));cbn in *;intuition congruence.
Qed.
Theorem code_decode n q (h:q<price n):encode n(decode n q)=q.
Proof.
 destruct q as [|x];[reflexivity|].
 pose proof(loc n x h)as hi. pose proof(positive n)as pos.
 set(i:=x/B n) in *. set(v:=x mod B n).
 assert(b:bits(n-1)(flags(i::earlier n i v)i)=v).
 { apply word_eq.
   - change(x mod B n < B n). apply Nat.mod_upper_bound. lia.
   - intros j hj. destruct(move n i j hi hj)as [lt [ne inv]].
     unfold flags. destruct(in_dec Nat.eq_dec (expandID i j)(i::earlier n i v))as [yes|no];
     cbn [In]in *;rewrite membership,inv in *;destruct(digit v j);intuition congruence. }
 cbn [decode encode]. fold i v. rewrite b. unfold i,v. f_equal. symmetry. apply Nat.div_mod. lia.
Qed.
Theorem same_code n h g (vh:valid n h)(e:same n h g):encode n h=encode n g.
Proof.
 destruct e as [eq mem]. destruct h as [|i t],g as [|j u];try discriminate;try reflexivity.
 cbn in eq. injection eq as eq. subst j. specialize(vh i(or_introl eq_refl)).
 cbn [encode]. f_equal. f_equal. apply bits_same. intros k hk.
 specialize(mem _ (proj1(move _ _ _ vh hk))). unfold flags.
 destruct(in_dec Nat.eq_dec (expandID i k)(i::t)),(in_dec Nat.eq_dec (expandID i k)(i::u));
   intuition congruence.
Qed.
