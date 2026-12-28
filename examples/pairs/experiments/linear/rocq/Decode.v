From Stdlib Require Import Arith Lia Bool List.
Require Import Diamond Bands Skew Witnesses.
Definition ink L h x y:=
 if h mod 2=?0 then band L(h/2)x y else skew L(h/2)x y.
Definition code d n x y:=ink (S d)(height d n)x y.
Lemma half h:(h mod 2=0 /\ h=2*(h/2)) \/ (h mod 2<>0 /\ h=2*(h/2)+1).
Proof.
 pose proof(Nat.div_mod h 2 ltac:(lia));pose proof(Nat.mod_upper_bound h 2 ltac:(lia));lia.
Qed.
Theorem fits h L (pos:0<h)(cap:h<=L)x y:ink L h x y<marks L h.
Proof.
 unfold ink. destruct(half h)as[[p q]|[p q]].
 - rewrite p;change (band L (h/2)x y<marks L h).
   pose proof(bandFits L (h/2) ltac:(lia) ltac:(lia) x y)as r.
   now rewrite <-q in r.
 - rewrite(proj2(Nat.eqb_neq _ _) p).
   pose proof(skewFits L (h/2) ltac:(lia) x y)as r. now rewrite <-q in r.
Qed.
Theorem ordered h L x y a b (cap:h<=L)(le:y<=b)(short:gap y b<h)
 (dist:gap x a+gap y b<L)(eq:ink L h x y=ink L h a b):x=a /\ y=b.
Proof.
 unfold ink in eq. destruct(half h)as[[p q]|[p q]].
 - rewrite p in eq. exact(bandSafe L(h/2)x y a b ltac:(lia) ltac:(lia) le ltac:(lia) dist eq).
 - rewrite(proj2(Nat.eqb_neq _ _)p)in eq.
   exact(skewSafe L(h/2)x y a b ltac:(lia) le ltac:(lia) dist eq).
Qed.
Theorem separate d n x y a b(short:gap y b<height d n)(dist:gap x a+gap y b<=d)
 (same:code d n x y=code d n a b):x=a /\ y=b.
Proof.
 assert(cap:height d n<=S d)by(unfold height;lia).
 destruct(Nat.le_ge_cases y b)as[le|le].
 - exact(ordered _ _ x y a b cap le short ltac:(lia) same).
 - destruct(ordered _ _ a b x y cap le ltac:(unfold gap in *;lia)
      ltac:(unfold gap in *;lia)(eq_sym same));auto.
Qed.

Definition agrees d n s f g c j k:=
 g<n /\ f+g<=n /\ j+g<=d /\ k<=g /\ code d n(s+j)(f+k)=c.
Theorem unique d n s f g c j k a b(one:agrees d n s f g c j k)
 (two:agrees d n s f g c a b):j=a /\ k=b.
Proof.
 destruct one as[l [_ [u [v e]]]]. destruct two as[_ [_ [p [q z]]]].
 destruct(separate d n (s+j)(f+k)(s+a)(f+b) ltac:(unfold height,gap;lia)
     ltac:(unfold gap;lia)(eq_trans e(eq_sym z)));lia.
Qed.

Definition options d g:=list_prod(seq 0(S(d-g)))(seq 0(S g)).
Definition matchInk d n s f c(p:nat*nat):=code d n(s+fst p)(f+snd p)=?c.
Definition decode d n s f g c:=
 if (g<?n)&&(f+g<=?n)&&(g<=?d) then find(matchInk d n s f c)(options d g) else None.
Lemma field d g j k:In(j,k)(options d g)<->j<=d-g /\ k<=g.
Proof. unfold options;rewrite in_prod_iff,!in_seq;lia. Qed.

Theorem correct d n s f g c j k(found:decode d n s f g c=Some(j,k)):
 agrees d n s f g c j k.
Proof.
 unfold decode in found.
 destruct((g<?n)&&(f+g<=?n)&&(g<=?d))eqn:h;[|discriminate].
 rewrite !andb_true_iff,Nat.ltb_lt,!Nat.leb_le in h.
 apply find_some in found. destruct found as[m y]. apply field in m.
 apply Nat.eqb_eq in y;cbn[fst snd]in y. unfold agrees;lia.
Qed.
Theorem reader d n s f g c j k:
 decode d n s f g c=Some(j,k)<->agrees d n s f g c j k.
Proof.
 split;[apply correct|]. intro ok.
 destruct(decode d n s f g c)as[[a b]|]eqn:eq.
 - destruct(unique _ _ _ _ _ _ _ _ _ _ (correct _ _ _ _ _ _ _ _ eq)ok);now subst.
 - destruct ok as[l [t [u [v e]]]]. unfold decode in eq.
   rewrite(proj2(Nat.ltb_lt _ _)l),(proj2(Nat.leb_le _ _)t),
      (proj2(Nat.leb_le g d)ltac:(lia))in eq.
   change (find(matchInk d n s f c)(options d g)=None) in eq.
   pose proof(find_none _ _ eq (j,k)(proj2(field d g j k)ltac:(lia)))as h.
   unfold matchInk in h. cbn[fst snd]in h;rewrite e,Nat.eqb_refl in h;discriminate.
Qed.
Theorem allHidden d n s f c:decode d n s f n c=None.
Proof. unfold decode;rewrite Nat.ltb_irrefl;reflexivity. Qed.
