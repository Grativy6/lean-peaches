(* Signed integer check of the rounded recurrence from BandControl. *)
From Stdlib Require Import Arith ZArith Lia.
Open Scope Z_scope.

Definition squareForm x := 16368508691*x*x+45045.
Definition correctAt x d := (2^d | squareForm x).
Definition K := 737319473986095.
Definition errorAt r := 1+K*r^2.
Definition size (k:nat) := 2^Z.of_nat k.
Definition unit k := 2^(size k+2).
Definition rawOne r := r*(3+K*r*r)/2.
Fixpoint kept (k:nat) :=
  match k with O=>1 | S j=> rawOne (kept j) mod unit k end.
Definition raw k := rawOne (kept k).
Definition discarded k := raw k/unit (S k).
Definition previous k := match k with O=>1|S j=>discarded j end.
Definition pays k e := correctAt (45045*kept k) (size k+Z.of_nat e).
Definition control := 45045*kept 23.

Lemma odd_mul x y (a:Z.Odd x) (b:Z.Odd y) : Z.Odd (x*y).
Proof. destruct a as [u hu], b as [v hv]. exists (2*u*v+u+v). rewrite hu,hv;ring. Qed.

Lemma odd_cancel (n k b:Z) (lo:0<=n) (odd:Z.Odd k) :
    (2^n | k*b) <-> (2^n|b).
Proof.
  split;[|apply Z.divide_mul_r].
  replace n with (Z.of_nat (Z.to_nat n)) by lia.
  generalize (Z.to_nat n). intros i. revert b.
  induction i as [|i ih];intros b paid.
  - change (1|b). apply Z.divide_1_l.
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r in paid |- * by lia.
    destruct paid as [x eq]. destruct odd as [u hu].
    set (c:=x*2^Z.of_nat i-u*b).
    assert (tw:b=2*c) by (unfold c;rewrite hu in eq;nia).
    assert (part:(2^Z.of_nat i|k*c)) by (exists x;rewrite tw in eq;nia).
    destruct (ih c part) as [y hy]. exists y. rewrite tw,hy;ring.
Qed.

Lemma size_positive k : 0<size k.
Proof. unfold size;apply Z.pow_pos_nonneg;lia. Qed.
Lemma unit_positive k : 0<unit k.
Proof. unfold unit. apply Z.pow_pos_nonneg;pose proof (size_positive k);lia. Qed.
Lemma unit4 k : unit k=4*2^size k.
Proof. unfold unit. rewrite Z.pow_add_r by (pose proof (size_positive k);lia).
       rewrite Z.mul_comm;reflexivity. Qed.
Lemma advance k : unit k ^ 2=4 * unit (S k).
Proof.
  unfold unit,size. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
  rewrite <-Z.pow_mul_r by (pose proof (size_positive k);unfold size in H;lia).
  replace 4 with (2^2) by reflexivity.
  rewrite <-Z.pow_add_r by (pose proof (size_positive k);unfold size in H;lia).
  f_equal;lia.
Qed.

Lemma forward k A (input:errorAt (kept k)=2*unit k*A) :
    errorAt (raw k)=4*unit (S k)*A^2*(3+errorAt (kept k)).
Proof.
  assert (equal:raw k=kept k*(1+unit k*A)).
  { unfold raw,rawOne. replace (3+K*kept k*kept k) with (2+errorAt (kept k)) by (unfold errorAt;ring).
    rewrite input.
    replace (kept k*(2+2*unit k*A)) with
      (kept k*(1+unit k*A)*2) by ring.
    apply Z.div_mul;lia. }
  rewrite equal,<-advance. unfold errorAt in *.
  replace (K*(kept k*(1+unit k*A))^2) with
     ((K*kept k^2)*(1+unit k*A)^2) by ring.
  replace (K*kept k^2) with (2*unit k*A-1) by lia. ring.
Qed.

Lemma parity x (e:Z.Even (errorAt x)) : Z.Odd x.
Proof.
  destruct (Z.Even_or_Odd x) as [[v hv]|];[|assumption].
  destruct e as [t eq]. unfold errorAt in eq. rewrite hv in eq.
  replace (K*(2*v)^2) with (2*(2*K*v^2)) in eq by ring. lia.
Qed.

Lemma local_step k A (h:errorAt (kept k)=2*unit k*A) :
    exists B, errorAt (kept (S k))=2*unit (S k)*B /\
      B mod 2=discarded k mod 2 /\ ((4|B)<->discarded k mod 4=2*(A mod 2)).
Proof.
  set (a:=discarded k). set (x:=kept (S k)).
  set (w:=2*2^size (S k)).
  assert (wide:unit (S k)=2*w) by (rewrite unit4;unfold w;ring).
  set (E:=K*(x+w*a)).
  set (B:=2*A^2*(3+errorAt (kept k))-a*E).
  assert (raw_val:raw k=x+unit (S k)*a).
  { change (raw k=raw k mod unit (S k)+unit (S k)*(raw k/unit (S k))).
    pose proof (Z.div_mod (raw k) (unit (S k)) ltac:(pose proof (unit_positive (S k));lia)).
    lia. }
  assert (eq:errorAt x=2*unit (S k)*B).
  { pose proof (forward _ _ h) as up. rewrite raw_val,wide in up.
    unfold B,E. rewrite wide. unfold errorAt in up |- *. ring_simplify in up. ring_simplify. lia. }
  assert (ox:Z.Odd x) by (apply parity;exists (unit (S k)*B);lia).
  assert (odd:Z.Odd E).
  { apply odd_mul.
    - exists 368659736993047;reflexivity.
    - destruct ox as [z ez]. exists (z + 2^size (S k)*a).
      unfold w;rewrite ez;ring. }
  assert (ea:Z.Even (A^2-A)).
  { destruct (Z.Even_or_Odd A) as [[t ht]|[t ht]].
    - exists (2*t^2-t);rewrite ht;ring.
    - exists (2*t^2+t);rewrite ht;ring. }
  assert (diff:(4|B-E*(2*A-a))).
  { destruct odd as [t ht]. destruct ea as [z hz].
    exists (z+A^2*(1+unit k*A)-A*t). unfold B.
    rewrite ht,h. ring_simplify;lia. }
  assert (cancel: (4|E*(2*A-a)) <-> (4|2*A-a)) by
    (apply (odd_cancel 2 E (2*A-a) ltac:(lia) odd)).
  assert (par:Z.Even (B+a)).
  { destruct odd as [t ht]. exists (A^2*(3+errorAt (kept k))-a*t).
    unfold B. rewrite ht. ring. }
  exists B. split;[exact eq|]. split.
  - destruct par as [z hz]. pose proof (Z.div_mod B 2 ltac:(lia)).
    pose proof (Z.div_mod a 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound B 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound a 2 ltac:(lia)). lia.
  - assert (equiv:(4|B)<->(4|E*(2*A-a))).
    { split.
      - intro z. replace (E*(2*A-a)) with (B-(B-E*(2*A-a))) by ring.
        apply Z.divide_sub_r;assumption.
      - intro z. replace B with ((B-E*(2*A-a))+E*(2*A-a)) by ring.
        apply Z.divide_add_r;assumption. }
    rewrite equiv,cancel. pose proof (Z.div_mod A 2 ltac:(lia)).
    pose proof (Z.div_mod a 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound A 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound a 4 ltac:(lia)).
    split;[intros [t ht];lia|intros step;exists (A/2-a/4);lia].
Qed.

Lemma carry k : exists A, errorAt (kept k)=2*unit k*A /\
   A mod 2=previous k mod 2.
Proof.
  induction k.
  - exists 46082467124131;split;reflexivity.
  - destruct IHk as [A [eq _]].
    destruct (local_step k A eq) as [B [live [same _]]].
    exists B. split;assumption.
Qed.

Lemma depth k A (h:errorAt (kept k)=2*unit k*A) (e:nat) :
    pays k (3+e) <-> (2^Z.of_nat e|A).
Proof.
  unfold pays,correctAt.
  replace (squareForm (45045*kept k)) with (45045*errorAt (kept k))
    by (unfold squareForm,errorAt,K;ring).
  pose proof (size_positive k).
  rewrite (odd_cancel (size k+Z.of_nat (3+e)) 45045 _ ltac:(lia) ltac:(exists 22522;reflexivity)).
  assert (price:2^(size k+Z.of_nat (3+e))=2*unit k*2^Z.of_nat e).
  { unfold unit. replace (size k+Z.of_nat (3+e)) with
       (1+(size k+2)+Z.of_nat e) by lia.
    rewrite Z.pow_add_r, Z.pow_add_r by lia. reflexivity. }
  rewrite price,h. apply Z.mul_divide_cancel_l.
  pose proof (unit_positive k);lia.
Qed.

Theorem three k : pays k 3.
Proof.
  destruct (carry k) as [A [h _]].
  apply (proj2 (depth k A h 0)).
  change (1|A). apply Z.divide_1_l.
Qed.
Theorem four k : pays (S k) 4 <-> discarded k mod 2=0.
Proof.
  destruct (carry k) as [A [h _]].
  destruct (local_step k A h) as [B [eq [par _]]].
  replace 4%nat with (3+1)%nat by reflexivity.
  rewrite (depth _ B eq 1). change ((2|B) <-> discarded k mod 2=0).
  rewrite <-par. symmetry;apply Z.mod_divide;lia.
Qed.
Theorem five k : pays (S k) 5 <-> discarded k mod 4=2*(previous k mod 2).
Proof.
  destruct (carry k) as [A [h old]].
  destruct (local_step k A h) as [B [eq [_ status]]].
  replace 5%nat with (3+2)%nat by reflexivity.
  rewrite (depth _ B eq 2), <-old. exact status.
Qed.

(* These are tiny observations about the unrounded quotients, separate
   from the 64 readings of the retained control. The computation for
   round 23 itself is carried by Lean and the Python control. *)
Definition Guards : Prop := previous 22 mod 2=0 /\ discarded 22 mod 4=2.
Definition precision := 8388612.
Definition oldDepth := 8388608.
Theorem through_guards (seen:Guards) :
    correctAt control precision /\ ~correctAt control (precision+1).
Proof.
  change (pays 23 4 /\ ~pays 23 5).
  destruct seen as [prior now]. split.
  - apply (proj2 (four 22)).
    rewrite <- (Z.mod_mod_divide (discarded 22) 4 2) by (try lia;exists 2;reflexivity).
    rewrite now;reflexivity.
  - intro too. pose proof (proj1 (five 22) too) as next.
    rewrite prior,now in next. discriminate.
Qed.
