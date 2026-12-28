From Stdlib Require Import Arith PeanoNat ZArith List Bool Lia.
Require Import PolynomialRows Pinch Track PascalJet.
Import ListNotations.
Open Scope Z_scope.

Lemma divisible e x : (bits e | x) -> x=bits e * high e x.
Proof.
 intro h. rewrite hi. apply Z.div_exact;[apply nonzero|].
 apply Z.mod_divide;auto using nonzero.
Qed.

Lemma raise_tail m xs g : tracks m xs g -> forall v,
    (v<=m)%nat -> vanish (v-4)%nat xs=true -> forall z,(bits v|16*g (4*z)).
Proof.
 intros h v bound ok z. apply drop with (4+(v-4))%nat;[lia|].
 rewrite concat. apply Z.mul_divide_mono_l.
 exact (vanishes m xs g h (v-4)%nat ltac:(lia) ok z).
Qed.

Lemma constant m a b xs g (d:nat) :
    tracks m (a::b::xs) g -> (d<=m)%nat ->
    low d a<>0 -> low d (4*b)=0 -> vanish (d-4)%nat xs=true ->
    forall z,~(bits d|g (4*z)).
Proof.
 intros [v [F [h [e [u [G [p [f t]]]]]]]] bound bad q tail z hit.
 apply bad. apply zero_test.
 assert (c:(bits d|v-a)) by (exact (drop d m _ bound h)).
 assert (s:(bits d|4*u)).
 { replace (4*u) with (4*(u-b)+4*b) by ring.
   apply Z.divide_add_r;[apply Z.divide_mul_r;exact (drop d m _ bound p)|now apply zero_test]. }
 pose proof (raise_tail m xs G t d bound tail z) as r.
 rewrite e,f in hit. replace a with
   (v+4*z*(u+4*z*G (4*z))-((v-a)+4*u*z+(16*G (4*z))*(z*z))) by ring.
 apply Z.divide_sub_r;[auto|]. apply Z.divide_add_r;
 [apply Z.divide_add_r;[auto|apply Z.divide_mul_l;auto]|apply Z.divide_mul_l;auto].
Qed.

Definition tangent (e:nat) (l:Z) (g:Z->Z) :=
  (exists a,l=2*a+1) /\
  forall z,exists h,g (4*z)=g 0+bits e*z*(l+2*z*h).

Lemma slope m a b xs g (e s:nat) :
  tracks m (a::b::xs) g -> (1<=s)%nat -> (e+s<=m)%nat ->
  low e (4*b)=0 -> high e (4*b) mod 2 = 1 -> vanish (e+1-4)%nat xs=true ->
  exists l,tangent e l g /\ agrees s l (high e (4*b)).
Proof.
 intros [v [F [hv [d [u [G [hu [f hg]]]]]]]] one bound q odd tail.
 pose proof (divisible _ _ (proj1 (zero_test e _) q)) as exact.
 assert (ab:(bits (e+s) | 4*(u-b))).
 { apply Z.divide_mul_r. exact (drop _ _ _ bound hu). }
 rewrite concat in ab. destruct ab as [c eq].
 set (L:= high e (4*b)). fold L in exact,odd.
 exists (L+bits s*c).
 assert (p:4*u=bits e*(L+bits s*c)) by nia.
 split.
 - split.
   + pose proof (Z.div_mod L 2 ltac:(lia)).
     destruct (depth_le _ _ one) as [r hr].
     change (bits s=r*2) in hr. exists (L/2+r*c). rewrite hr. nia.
   + intro z. destruct (raise_tail m xs G hg (e+1)%nat ltac:(lia) tail z) as [h r].
     rewrite concat in r. change (16*G (4*z)=h*(bits e*2)) in r.
     exists h. rewrite d,f,(d 0). 
     replace (v+4*z*(u+4*z*G (4*z))) with (v+z*(4*u)+z*z*(16*G (4*z))) by ring.
     rewrite p,r. ring.
 - exists c;ring.
Qed.

(* If a target is deep at the center, the exact odd slope pins the first bits
   of any passing displacement, even without evaluating the full count. *)
Lemma forced e l g z h : tangent e l g ->
  (bits (e+h)|g 0) -> (bits (e+h)|g (4*z)) -> (bits h|z).
Proof.
 intros [[a odd] eq] first hit. destruct (eq z) as [j u].
 pose proof (Z.divide_sub_r _ _ _ hit first) as diff. rewrite concat in diff.
 replace (g (4*z)-g 0) with (bits e*((2*(a+z*j)+1)*z)) in diff by (rewrite u,odd;ring).
 apply (proj1 (Z.mul_divide_cancel_l _ _ _ (nonzero _))) in diff.
 exact (cancel_odd _ _ _ diff).
Qed.

Lemma lift_digit e l g z h D s a : tangent e l g ->
  g 0=bits (e+h)*D -> (bits (e+h+s)|g (4*z)) -> (s<=h+1)%nat ->
  (bits s|D+l*a) -> exists t,z=bits h*t /\ (bits s|t-a).
Proof.
 intros tg p hit small pass.
 assert (first:(bits (e+h)|g 0)) by (rewrite p;apply Z.divide_factor_l).
 destruct (forced e l g z h tg first (drop (e+h) (e+h+s) _ ltac:(lia) hit)) as [t u].
 assert (Zeq:z=bits h*t) by (rewrite u;ring). exists t. split;[assumption|].
 destruct tg as [[r odd] eq]. destruct (eq z) as [j v].
 rewrite concat in hit.
 replace (g (4*z)) with (bits (e+h)*(D+l*t+2*bits h*t*t*j)) in hit.
 2:{ rewrite v,p,Zeq,concat. ring. }
 apply (proj1 (Z.mul_divide_cancel_l _ _ _ (nonzero _))) in hit.
 assert (tail:(bits s|2*bits h*t*t*j)).
 { do 3 apply Z.divide_mul_l.
   replace (2*bits h) with (bits (h+1)) by (rewrite concat;change (bits h*2=2*bits h);ring).
   apply depth_le. exact small. }
 pose proof (Z.divide_sub_r _ _ _ (Z.divide_sub_r _ _ _ hit tail) pass) as diff.
 replace (D+l*t+2*bits h*t*t*j-2*bits h*t*t*j-(D+l*a)) with (l*(t-a)) in diff by ring.
 rewrite odd in diff. exact (cancel_odd _ _ _ diff).
Qed.
