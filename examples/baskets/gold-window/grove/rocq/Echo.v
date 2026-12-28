From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave.
Import ListNotations.
Open Scope Z_scope.

Definition orbit(n:nat):Z:=Z.of_nat((4^n)%nat).
Definition Axial(n:Z):=live n /\ forall a b,Rep n a b->b=0.
Theorem positive (n:nat):0<orbit n.
Proof. unfold orbit;pose proof(Nat.pow_nonzero 4 n(ltac:(lia)));lia. Qed.
Theorem grows {i j:nat}(h:(i<j)%nat):orbit i<orbit j.
Proof. unfold orbit;apply Nat2Z.inj_lt;apply Nat.pow_lt_mono_r;lia. Qed.
Theorem next (n:nat):orbit(S n)=4*orbit n.
Proof. unfold orbit;rewrite Nat.pow_succ_r by lia;rewrite Nat2Z.inj_mul;reflexivity. Qed.
Theorem parity {a b n:Z}(t:norm a b=4*n):a mod 2=0 /\ b mod 2=0.
Proof.
 assert(u:norm a b mod 2=0)by(rewrite t;replace(4*n)with((2*n)*2)by ring;apply Z.mod_mul;lia).
 unfold norm in u. rewrite Z.add_mod in u by lia. rewrite (Z.add_mod (a*a)(a*b))in u by lia.
 rewrite (Z.mul_mod a a 2),(Z.mul_mod a b 2),(Z.mul_mod b b 2)in u by lia.
 pose proof(Z.mod_pos_bound a 2(ltac:(lia)));pose proof(Z.mod_pos_bound b 2(ltac:(lia))).
 assert(e:a mod 2=0 \/ a mod 2=1)by lia. assert(f:b mod 2=0 \/ b mod 2=1)by lia.
 destruct e as[e|e],f as[f|f];rewrite e,f in u;vm_compute in u;try discriminate;lia.
Qed.
Theorem half {a b n:Z}(t:Rep(4*n)a b):Rep n(a/2)(b/2) /\ a=2*(a/2) /\ b=2*(b/2).
Proof.
 destruct t as[g[v h]];destruct(parity h)as[i j].
 pose proof(Z.div_mod a 2(ltac:(lia)))as y;pose proof(Z.div_mod b 2(ltac:(lia)))as z.
 pose proof(Direction.scale 2(a/2)(b/2))as s.
 replace(2*(a/2))with a in s by lia;replace(2*(b/2))with b in s by lia.
 unfold Rep;lia.
Qed.
Theorem stable {n:Z}(t:Axial n):Axial(4*n).
Proof.
 split.
 - destruct(proj1 t)as[a[b g]]. exists(2*a),(2*b);rewrite Direction.scale,g;lia.
 - intros a b h. destruct(half h)as[p[_ e]];rewrite(proj2 t _ _ p)in e;lia.
Qed.
Theorem base : Axial 1.
Proof. split;[exists 1,0;reflexivity|intros a b r;unfold Rep,norm in r;nia]. Qed.
Theorem aligned (n:nat):Axial(orbit n).
Proof. induction n as[|n ih];[exact base|rewrite next;now apply stable]. Qed.
Theorem covers_all (i j:nat):covers(orbit i)(orbit j).
Proof.
 intros a b u;destruct(wedge(positive j)(proj1(aligned j)))as[c[d v]].
 exists c,d;split;[assumption|rewrite(proj2(aligned i)_ _ u),(proj2(aligned j)_ _ v);ring].
Qed.
Theorem identical (i j:nat):profile(orbit i)(orbit j).
Proof. exact(conj(proj1(aligned i))(conj(covers_all i j)(covers_all j i))). Qed.
Theorem repeat_label {l:list nat}(lab:nat->nat)(d:NoDup l)
 (rich:~NoDup(map lab l)):exists i,In i l /\ exists j,In j l /\ (i<j)%nat /\ lab i=lab j.
Proof.
 induction d as[|t xs u v ih];[exfalso;apply rich;constructor|].
 destruct(in_dec Nat.eq_dec(lab t)(map lab xs))as[a|a].
 - apply in_map_iff in a;destruct a as[j[g h]].
   assert(x:j<>t)by(intros ->;contradiction).
   destruct(Nat.lt_ge_cases t j)as[m|m].
   + exists t;split;[now left|exists j;split;[now right|split;[lia|congruence]]].
   + exists j;split;[now right|exists t;split;[now left|split;[lia|assumption]]].
 - assert(~NoDup(map lab xs))by(intro d;apply rich;cbn[map];now constructor).
   destruct(ih H)as[i[g[j[h p]]]]. exists i;split;[now right|exists j;split;[now right|exact p]].
Qed.
Theorem unavoidable (lab:Z->nat)(codes:list nat)(h:forall k,In(lab(orbit k))codes):
 exists i j,0<i /\ i<j /\ profile i j /\ lab i=lab j.
Proof.
 set(l:=seq 0(S(length codes))). set(f:=fun k=>lab(orbit k)).
 assert(q:~NoDup(map f l)).
 { intro a. assert(b:incl(map f l)codes).
   { intros t u;apply in_map_iff in u;destruct u as[k[<- _]];apply h. }
   pose proof(NoDup_incl_length a b);unfold l in *;rewrite length_map,length_seq in H;lia. }
 destruct(repeat_label f(seq_NoDup _ _)q)as[i[_[j[_[v r]]]]].
 exists(orbit i),(orbit j);exact(conj(positive i)(conj(grows v)(conj(identical i j)r))).
Qed.
