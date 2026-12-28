From Stdlib Require Import Arith Lia List Permutation.
Require Import Meter.
Import ListNotations.

Definition width (N s:nat):=Nat.gcd s N.
Definition period N s:=N/width N s.
Definition step N s:=s/width N s.
Definition run N s i k:=reading N (s*k) i.
Definition tape N s i:=map (run N s i)(seq 0(period N s)).
Definition total (xs:list nat):=fold_right Nat.add 0 xs.
Definition unpack N s xs:=total xs-total(tape N s 0).
Definition Full N s:=forall i j,i<N->j<N->tape N s i=tape N s j->i=j.

Lemma parts N s(pos:0<N):
 0<width N s /\ width N s<=N /\ 0<period N s /\
 s=width N s*step N s /\ N=width N s*period N s /\
 Nat.gcd (period N s)(step N s)=1.
Proof.
 destruct(Nat.gcd_divide_l s N)as[a e].
 destruct(Nat.gcd_divide_r s N)as[p h].
 set(g:=Nat.gcd s N)in *.
 assert(lo:0<g)by(destruct g;nia).
 assert(u:period N s=p).
 { change (N/g=p). symmetry. apply(Nat.div_unique _ _ _ 0);nia. }
 assert(v:step N s=a).
 { change (s/g=a). symmetry. apply(Nat.div_unique _ _ _ 0);nia. }
 rewrite u,v. change (0<g /\ g<=N /\ 0<p /\ s=g*a /\ N=g*p /\ Nat.gcd p a=1).
 assert(eq:Nat.gcd (a*g)(p*g)=g)by(rewrite <-e,<-h;reflexivity).
 rewrite Nat.gcd_mul_mono_r,Nat.gcd_comm in eq.
 assert(co:Nat.gcd p a=1).
 { apply(proj1(Nat.mul_cancel_r _ _ g ltac:(lia))). rewrite Nat.mul_1_l;exact eq. }
 assert(pp:0<p)by(destruct p;nia). repeat split;nia.
Qed.

Theorem reduced N s i k(pos:0<N):
 run N s i k=(i/width N s+step N s*k)/period N s.
Proof.
 destruct(parts _ s pos)as[lo[_[lp[es[en _]]]]].
 set(g:=width N s)in *;set(a:=step N s)in *;set(p:=period N s)in *.
 pose proof(Nat.div_mod i g ltac:(lia))as e.
 pose proof(Nat.mod_upper_bound i g ltac:(lia))as r.
 pose proof(Nat.div_mod(i/g+a*k)p ltac:(lia))as u.
 pose proof(Nat.mod_upper_bound(i/g+a*k)p ltac:(lia))as v.
 unfold run,reading. symmetry.
 apply(Nat.div_unique _ _ _ (g*((i/g+a*k)mod p)+i mod g)).
 - nia.
 - replace (i+s*k)with (g*(i/g+a*k)+i mod g)by(rewrite es;nia).
   rewrite en at 1. rewrite u at 1;nia.
Qed.

Lemma rotateInjective p a c (pos:0<p)(co:Nat.gcd p a=1):
 forall i j,i<p->j<p->(c+a*i)mod p=(c+a*j)mod p->i=j.
Proof.
 assert(ord:forall i j,i<=j->j<p->(c+a*i)mod p=(c+a*j)mod p->i=j).
 { intros i j le hj h.
   pose proof(Nat.div_mod(c+a*i)p ltac:(lia))as u.
   pose proof(Nat.div_mod(c+a*j)p ltac:(lia))as v.
   assert(div:Nat.divide p(a*(j-i))).
   { exists((c+a*j)/p-(c+a*i)/p).
     rewrite Nat.mul_sub_distr_l,Nat.mul_sub_distr_r;lia. }
   pose proof(Nat.gauss _ _ _ div co)as w.
   destruct(Nat.eq_dec i j);[assumption|].
   pose proof(Nat.divide_pos_le p(j-i)ltac:(lia)w);lia. }
 intros i j hi hj e. destruct(Nat.le_ge_cases i j).
 - exact(ord i j ltac:(lia)hj e).
 - symmetry;exact(ord j i ltac:(lia)hi(eq_sym e)).
Qed.
Theorem residues p a c(pos:0<p)(co:Nat.gcd p a=1):
 Permutation (map(fun k=>(c+a*k)mod p)(seq 0 p))(seq 0 p).
Proof.
 apply NoDup_Permutation_bis.
 - apply fresh;exact(rotateInjective _ _ c pos co).
 - rewrite length_map;lia.
 - intros r seen. apply in_map_iff in seen as[i[<- _]].
   apply in_seq. pose proof(Nat.mod_upper_bound(c+a*i)p ltac:(lia));lia.
Qed.

Lemma sumPerm xs ys (perm:Permutation xs ys):total xs=total ys.
Proof. unfold total;induction perm;cbn[fold_right]in *;lia. Qed.
Lemma balance p a c xs(pos:0<p):
 p*total(map(fun k=>(c+a*k)/p)xs)+total(map(fun k=>(c+a*k)mod p)xs)=
 length xs*c+total(map(fun k=>a*k)xs).
Proof.
 induction xs as[|x xs ih];[cbn[total fold_right map length];nia|].
 pose proof(Nat.div_mod(c+a*x)p ltac:(lia)).
 unfold total in *. cbn[map length fold_right];nia.
Qed.
Lemma complete p a c(pos:0<p)(co:Nat.gcd p a=1):
 total(map(fun k=>(c+a*k)/p)(seq 0 p))=
 total(map(fun k=>(0+a*k)/p)(seq 0 p))+c.
Proof.
 pose proof(balance p a c(seq 0 p)pos)as one.
 pose proof(balance p a 0(seq 0 p)pos)as two.
 rewrite (sumPerm _ _ (residues _ _ c pos co)),length_seq in one.
 rewrite (sumPerm _ _ (residues _ _ 0 pos co)),length_seq in two.
 apply(proj1(Nat.mul_cancel_l _ _ p ltac:(lia)));nia.
Qed.

Lemma converted N s i(pos:0<N):
 tape N s i=map(fun k=>(i/width N s+step N s*k)/period N s)(seq 0(period N s)).
Proof. apply map_ext;intro k;apply reduced;exact pos. Qed.

Theorem rawSum N s i(pos:0<N):
 total(tape N s i)=total(tape N s 0)+i/width N s.
Proof.
 destruct(parts _ s pos)as[lo[_[lp[_[_ co]]]]].
 rewrite (converted N s i pos),(converted N s 0 pos).
 rewrite (Nat.div_small 0 _ lo).
 exact(complete _ _ _ lp co).
Qed.
Theorem shuffled N s i xs(pos:0<N)(perm:Permutation xs(tape N s i)):
 unpack N s xs=i/width N s.
Proof. unfold unpack. rewrite (sumPerm _ _ perm),(rawSum N s i pos);lia. Qed.

Theorem oneCycle N s i j(pos:0<N):
 tape N s i=tape N s j<->i/width N s=j/width N s.
Proof.
 split.
 - intro h. apply(f_equal total)in h.
   rewrite (rawSum _ _ i pos),(rawSum _ _ j pos)in h;lia.
 - intro eq. rewrite(converted N s i pos),(converted N s j pos),eq;reflexivity.
Qed.

Theorem full_iff N s(pos:0<N):Full N s<->width N s=1.
Proof.
 destruct(parts _ s pos)as[lo[le _]].
 split.
 - intro yes. destruct(Nat.eq_dec (width N s)1);[assumption|].
   assert(eq:tape N s 0=tape N s 1).
   { apply(oneCycle N s 0 1 pos).
     rewrite (Nat.div_small 0 _ lo),(Nat.div_small 1(width N s)ltac:(lia));reflexivity. }
   specialize(yes 0 1 pos ltac:(lia)eq);lia.
 - intros e i j _ _ same. apply(oneCycle N s i j pos)in same.
   rewrite e,!Nat.div_1_r in same;exact same.
Qed.
