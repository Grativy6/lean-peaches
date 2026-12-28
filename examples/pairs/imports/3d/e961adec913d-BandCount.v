(* Count the low choices after imposing a test on each block with a
   fixed prefix. This proof never assumes statistical independence. *)
From Stdlib Require Import Arith PeanoNat Lia List.
Open Scope nat_scope.

Fixpoint total (size:nat) (p:nat->bool) :=
  match size with O=>0 | S i=>total i p+if p i then 1 else 0 end.
Lemma ext n f g : (forall i,i<n->f i=g i) -> total n f=total n g.
Proof.
  intro E. induction n;[easy|]. cbn [total]. rewrite E by lia.
  now rewrite IHn by (intros;apply E;lia).
Qed.
Lemma pieces m n f : total (m+n) f=total m f+total n (fun j=>f (m+j)).
Proof.
  induction n;[rewrite Nat.add_0_r;cbn [total];lia|].
  rewrite Nat.add_succ_r. cbn [total]. rewrite IHn;lia.
Qed.
Lemma suffix D B (b:bool) :
  total D (fun j=>andb b (B<=?j))=if b then D-B else 0.
Proof.
  induction D;[destruct b;easy|].
  cbn [total]. rewrite IHD. destruct (B<=?D) eqn:R;
    [apply Nat.leb_le in R|apply Nat.leb_gt in R]; destruct b;cbn [andb];lia.
Qed.

Definition fixed (D:nat) (p:nat->bool) :=
  forall q j, j<D -> p (q*D+j)=p (q*D).

Lemma chunks A D B p : fixed D p ->
   total (A*D) (fun i=>andb (p i) (B<=?i mod D))=
   total A (fun q=>p (q*D))*(D-B).
Proof.
  intro F. induction A;[easy|].
  replace (S A*D) with (A*D+D) by nia. rewrite pieces,IHA.
  assert (E:total D (fun j=>andb (p (A*D+j)) (B<=?(A*D+j) mod D))=
    total D (fun j=>andb (p (A*D)) (B<=?j))).
  { apply ext. intros j J. rewrite F by lia.
    replace (A*D+j) with (j+A*D) by lia. rewrite Nat.Div0.mod_add.
    now rewrite Nat.mod_small by lia. }
  rewrite E,suffix. cbn [total]. rewrite Nat.mul_add_distr_r.
  destruct (p (A*D));lia.
Qed.

Lemma group A D p : fixed D p ->
   total (A*D) p=total A (fun q=>p (q*D))*D.
Proof.
  intro F. pose proof (chunks A D 0 p F) as H.
  rewrite Nat.sub_0_r in H. rewrite <-H. apply ext.
  intros i E. destruct (p i);reflexivity.
Qed.
Definition lit m s r i := 2^(m-s-r)<=?i mod 2^(m-s).
Lemma fresh m s r p : 1<=s -> s+r<=m -> fixed (2^(m-s)) p ->
   total (2^(m-1)) (fun i=>andb (p i) (lit m s r i))*2^r =
   total (2^(m-1)) p * (2^r-1).
Proof.
  intros L U F. unfold lit.
  replace (2^(m-1)) with (2^(s-1)*2^(m-s))
      by (rewrite <-Nat.pow_add_r;f_equal;lia).
  rewrite (chunks _ _ _ _ F),(group _ _ _ F).
  set (D:=2^(m-s)). set (B:=2^(m-s-r)).
  assert (V:D=B*2^r) by (unfold D,B;rewrite <-Nat.pow_add_r;f_equal;lia).
  set (A:=total _ _). rewrite V.
  replace (B*2^r-B) with (B*(2^r-1)) by (rewrite Nat.mul_sub_distr_l;lia).
  ring.
Qed.

Lemma prefix m a r s : a+r<=s -> s<=m -> fixed (2^(m-s)) (lit m a r).
Proof.
  intros L H q j J. unfold lit.
  set (W:=2^(m-s)). set (B:=2^(m-a-r)).
  assert (P:B<>0) by (apply Nat.pow_nonzero;lia).
  assert (V:2^(m-a)=B*2^r) by (unfold B;rewrite <-Nat.pow_add_r;f_equal;lia).
  assert (X:B=W*2^(s-a-r)) by (unfold B,W;rewrite <-Nat.pow_add_r;f_equal;lia).
  assert (A:(q*W+j)/B=q*W/B).
  { rewrite X,<- !Nat.Div0.div_div.
    replace (q*W+j) with (j+q*W) by lia.
    rewrite Nat.div_add by lia. rewrite (Nat.div_small j W J).
    rewrite (Nat.div_mul q W) by lia. easy. }
  rewrite V,!Nat.Div0.mod_mul_r,A.
  pose proof (Nat.mod_upper_bound (q*W+j) _ P).
  pose proof (Nat.mod_upper_bound (q*W) _ P).
  set (u:=q*W/B mod 2^r).
  destruct (Nat.eq_dec u 0) as [Z|Z].
  - rewrite Z,Nat.mul_0_r,!Nat.add_0_r. transitivity false;[|symmetry];apply Nat.leb_gt;lia.
  - assert (D:B<=B*u) by (pose proof (Nat.mul_le_mono_l 1 u B ltac:(lia));lia).
    transitivity true;[|symmetry];apply Nat.leb_le;lia.
Qed.

Fixpoint stage j :=
   match j with O=>7 | S i=>2^(stage i)-(stage i+i+9) end.
Lemma big r : 7<=r -> 4*r+10<=2^r.
Proof.
  intro H. induction H;[cbn;lia|]. rewrite Nat.pow_succ_r by lia. lia.
Qed.
Lemma lower j : j+7<=stage j.
Proof.
  induction j;[easy|]. assert (H:7<=stage j) by lia.
  pose proof (big _ H). cbn [stage]. lia.
Qed.
Lemma spaced j : stage j+j+10<=stage (S j).
Proof.
  pose proof (lower j). pose proof (big (stage j) ltac:(lia)).
  cbn [stage]. lia.
Qed.
Lemma growing i j : i<=j -> stage i<=stage j.
Proof. intro E. induction E;[lia|pose proof (spaced m);lia]. Qed.

(* Bounded search for the same least stage as the Lean definition. *)
Fixpoint visit p i :=
  match i with
  | O=>0
  | S j=>let x:=visit p j in if stage x<=?p then S x else x
  end.
Definition levels m := visit (Nat.log2 m) (Nat.log2 m).
Lemma stamp p i : (forall j,j<visit p i -> stage j<=p) /\
   (i<=visit p i \/ p<stage (visit p i)).
Proof.
  induction i;[cbn [visit];split;[intros;lia|left;lia]|]. cbn [visit]. destruct IHi as [A B].
  destruct (stage (visit p i)<=?p) eqn:T.
  - apply Nat.leb_le in T. split;[intros j J;pose proof (growing j (visit p i) ltac:(lia));lia|lia].
  - apply Nat.leb_gt in T. auto.
Qed.
Lemma least m : Nat.log2 m < stage (levels m) /\
  forall j,j<levels m -> stage j<=Nat.log2 m.
Proof.
  unfold levels. destruct (stamp (Nat.log2 m) (Nat.log2 m)) as [J X].
  pose proof (lower (visit (Nat.log2 m) (Nat.log2 m))). split;[lia|easy].
Qed.
Lemma room m j : 28<=m -> j<levels m -> 1<=stage (S j)-1 /\ stage (S j)-1+(j+10)<=m.
Proof.
  intros H J. pose proof (proj2 (least m) j J) as T.
  pose proof (Nat.pow_le_mono_r 2 _ _ ltac:(lia) T) as A.
  pose proof (Nat.log2_spec m ltac:(lia)).
  pose proof (lower j). pose proof (lower (S j)). pose proof (big (stage j) ltac:(lia)).
  cbn [stage] in *. lia.
Qed.

Fixpoint portion m n x :=
  match n with O=>lit m 6 7 x
  | S j=>andb (portion m j x) (lit m (stage (S j)-1) (j+10) x) end.
Definition hits m n := total (2^(m-1)) (portion m n).
Definition answered m := hits m (levels m).
Fixpoint slots n := match n with O=>128 | S j=>slots j*2^(j+10) end.
Fixpoint bright n := match n with O=>127 | S j=>bright j*(2^(j+10)-1) end.

Lemma before m n s : stage (S n)-1<=s -> s<=m ->
   fixed (2^(m-s)) (portion m n).
Proof.
  induction n;intros L H.
  - assert (E:stage 1=112) by reflexivity. apply (prefix _ 6 7);lia.
  - pose proof (spaced (S n)). unfold fixed. intros q j J.
    cbn [portion]. rewrite (IHn ltac:(lia) H q j J).
    now rewrite (prefix m (stage (S n)-1) (n+10) s ltac:(lia) H q j J).
Qed.

Lemma first m : 28<=m -> hits m 0*128=2^(m-1)*127.
Proof.
  intro L. pose proof (fresh m 6 7 (fun _=>true) ltac:(lia) ltac:(lia) ltac:(intros;red;easy)) as V.
  assert (T:forall x,total x (fun _=>true)=x) by (induction x;cbn [total];lia).
  rewrite T in V. exact V.
Qed.
Lemma advance m n : 28<=m -> n<levels m ->
  hits m (S n)*2^(n+10)=hits m n*(2^(n+10)-1).
Proof.
  intros L E. destruct (room m n L E) as [A B].
  exact (fresh m _ _ _ A B (before m n (stage (S n)-1) (Nat.le_refl _) ltac:(lia))).
Qed.

Theorem product m n : 28<=m -> n<=levels m ->
  hits m n*slots n=2^(m-1)*bright n.
Proof.
  intro L. induction n;intro E;[now apply first|].
  specialize (IHn ltac:(lia)). pose proof (advance m n L E) as H.
  cbn [slots bright]. rewrite Nat.mul_comm with (n:=slots n),Nat.mul_assoc,H.
  rewrite Nat.mul_comm with (n:=hits m n*(2^(n+10)-1)),Nat.mul_assoc.
  rewrite Nat.mul_comm with (n:=slots n),IHn. ring.
Qed.

(* The slack survives every finite number of windows. *)
Lemma gain_gen a r : 0<r -> (a*(r*2)+1)*((a+1)*r)<=(a*r+1)*(2*(a+1)*r-1).
Proof.
  intro H. apply (Nat.add_le_mono_r _ _ (a*r+1)).
  replace ((a*r+1)*(2*(a+1)*r-1)+(a*r+1))
     with ((a*r+1)*((2*(a+1)*r-1)+1)) by ring.
  rewrite Nat.sub_add by nia.
  eapply Nat.le_trans with (m:=(a*(r*2)+1)*((a+1)*r)+a*r+r);[lia|].
  apply Nat.eq_le_incl. ring.
Qed.

Lemma gain r : 0<r -> (511*(r*2)+1)*(512*r)<=(511*r+1)*(1024*r-1).
Proof. exact (gain_gen 511 r). Qed.

Lemma rearrange a b c d : a*b*c*d=a*d*b*c.
Proof. ring. Qed.
Lemma rearrange2 a b c d : a*(2*c*d)*b*(c*d)=a*b*(c*(2*d))*(c*d).
Proof. ring. Qed.

Theorem margin m n : 28<=m -> n<=levels m ->
   2^(m-1)*127*(511*2^n+1)<=hits m n*128*(512*2^n).
Proof.
  intro L. induction n;intro E.
  - rewrite first by lia. apply Nat.le_refl.
  - specialize (IHn ltac:(lia)). pose proof (advance _ _ L E) as H.
    rewrite Nat.pow_add_r in H.
    replace (2^n*2^10) with (1024*2^n) in H by (rewrite Nat.mul_comm;reflexivity).
    rewrite Nat.pow_succ_r by lia. set (r:=2^n) in *.
    assert (P:0<r) by (unfold r;pose proof (Nat.pow_nonzero 2 n ltac:(lia));lia).
    apply (proj2 (Nat.mul_le_mono_pos_r _ _ (512*r) ltac:(lia))).
    rewrite <-Nat.mul_assoc with (n:=2^(m-1)*127).
    eapply Nat.le_trans;[apply Nat.mul_le_mono_l;rewrite Nat.mul_comm with (n:=2) (m:=r);exact (gain r P)|].
    rewrite Nat.mul_assoc with (n:=2^(m-1)*127).
    eapply Nat.le_trans;[apply Nat.mul_le_mono_r;exact IHn|].
    apply Nat.eq_le_incl.
    rewrite rearrange,<-H.
    exact (rearrange2 (hits m (S n)) 128 512 r).
Qed.

Lemma improve T A r a b :
  0<T -> 0<r -> 0<a ->
  T*a*(b*r+1)<=A*(a+1)*((b+1)*r) ->
  a*b*T < (a+1)*(b+1)*A.
Proof.
  intros P U V Q. apply (proj2 (Nat.mul_lt_mono_pos_r r _ _ U)).
  replace ((a+1)*(b+1)*A*r) with (A*(a+1)*((b+1)*r)) by ring.
  eapply Nat.lt_le_trans;[|exact Q].
  replace (a*b*T*r) with (T*a*(b*r)) by ring.
  apply (proj1 (Nat.mul_lt_mono_pos_l (T*a) _ _ (Nat.mul_pos_pos _ _ P V))). lia.
Qed.
Theorem better m : 28<=m ->
  127*511*2^(m-1)<128*512*answered m.
Proof.
  intro H. pose proof (margin m (levels m) H (Nat.le_refl _)) as E.
  apply (improve _ _ (2^levels m) 127 511).
  - pose proof (Nat.pow_nonzero 2 (m-1) ltac:(lia));lia.
  - pose proof (Nat.pow_nonzero 2 (levels m) ltac:(lia));lia.
  - lia.
  - exact E.
Qed.

Lemma relax T A p q a b : 0<a -> p*a<=b ->
   b*T<a*q*A -> p*T<q*A.
Proof.
  intros H L U. apply (proj2 (Nat.mul_lt_mono_pos_l a _ _ H)).
  rewrite Nat.mul_assoc, (Nat.mul_comm a p),Nat.mul_assoc.
  eapply Nat.le_lt_trans;[|exact U]. apply Nat.mul_le_mono_r;assumption.
Qed.
Theorem share m : 28<=m -> 507*2^(m-1)<512*answered m.
Proof.
  intro H. apply (relax _ _ 507 512 128 (127*511) ltac:(lia)).
  - vm_compute;apply Nat.le_succ_diag_r.
  - exact (better m H).
Qed.
