(* Linear recovery from the two readings per root.
   The eighth limit only needs the first eleven columns diagonal. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import LiftBits WordRows.
Require SplitRows PolynomialRows.
Open Scope Z_scope.

Definition dual := nat->nat->Z*Z.
Definition weight (w:Z*Z) a b := fst w*a+snd w*b.
Definition score r (v e:matrix) (b:dual) k j :=
  sum r (fun i=>weight (b k i) (v i j) (e i j)).
Definition matches_rows n r p (v e:matrix) (x y:vec) :=
  forall i,(i<r)%nat->dot n (v i) x=dot n (v i) y /\ same p (dot n (e i) x) (dot n (e i) y).

Lemma commute m n (f:nat->nat->Z) :
  sum m (fun j=>sum n (fun i=>f j i))=sum n (fun i=>sum m (fun j=>f j i)).
Proof.
  induction m as [|m ih].
  - cbn [sum]. symmetry. induction n;[reflexivity|cbn [sum];rewrite IHn;ring].
  - cbn [sum]. rewrite sum_add,ih. reflexivity.
Qed.
Lemma regroup n r v e b k x :
  dot n (score r v e b k) x =
    sum r (fun i=>weight (b k i) (dot n (v i) x) (dot n (e i) x)).
Proof.
  unfold dot,score,weight. rewrite sum_add.
  replace (sum n (fun j=>sum r (fun i=>fst (b k i)*v i j+snd (b k i)*e i j)*x j))
    with (sum n (fun j=>sum r (fun i=>(fst (b k i)*v i j+snd (b k i)*e i j)*x j))).
  - rewrite commute. rewrite <-sum_add. apply sum_eq. intros i m.
    rewrite <-!sum_scale,<-sum_add. apply sum_eq. intros j t. ring.
  - apply sum_eq. intros j t. rewrite (Z.mul_comm (sum _ _) (x j)),<-sum_scale.
    apply sum_eq. intros i m. ring.
Qed.

Lemma recover n r p v e b x y (h:matches_rows n r p v e x y) k :
    same p (dot n (score r v e b k) x) (dot n (score r v e b k) y).
Proof.
  rewrite !regroup. apply sum_same. intros i m. destruct (h _ m) as [eq tag].
  unfold weight. rewrite eq. apply plus;[apply refl|apply mul;[apply refl|exact tag]].
Qed.

Definition diag gain (i j:nat) := if Nat.eqb i j then gain else 0.
Lemma delta n gain i (x:vec) :
  dot n (diag gain i) x = if Nat.ltb i n then gain*x i else 0.
Proof.
  unfold dot,diag. induction n as [|n ih].
  - now destruct i.
  - cbn [sum]. rewrite ih. destruct (Nat.eqb_spec i n) as [->|ne].
    + rewrite Nat.ltb_irrefl. destruct (Nat.ltb_spec n (S n));[ring|lia].
    + destruct (Nat.ltb_spec i n),(Nat.ltb_spec i (S n));try lia;ring.
Qed.

Definition along n r p (v e:matrix) (b:dual) gain :=
  forall i j,(i<n)%nat -> (j<n)%nat ->
    same p (score r v e b i j) (diag gain i j).

Lemma axis n p (z:vec) gain i (x:vec) (h:forall j,(j<n)%nat->same p (z j) (diag gain i j)) :
    same p (dot n z x) (if Nat.ltb i n then gain*x i else 0).
Proof.
  rewrite <-(delta n gain i x). apply sum_same. intros j m. apply mul;[now apply h|apply refl].
Qed.

Lemma low_result q a b (pos:0<=q) (obs:same (q+1) (2^q*a) (2^q*b)) : a mod 2=b mod 2.
Proof. apply scale in obs;[apply mod_iff in obs;[exact obs|lia]|lia|lia]. Qed.

Theorem straight n r q v e b (pos:0<=q) (d:along n r (q+1) v e b (2^q)) :
    recoverable n r (q+1) v e.
Proof.
  intros x y _ _ h i m.
  pose proof (recover n r (q+1) v e b x y h i) as rec.
  pose proof (axis n (q+1) (score r v e b i) (2^q) i x (fun j hj=>d i j m hj)) as xx.
  pose proof (axis n (q+1) (score r v e b i) (2^q) i y (fun j hj=>d i j m hj)) as yy.
  rewrite (proj2 (Nat.ltb_lt i n) m) in xx,yy.
  apply (low_result _ _ _ pos). eapply chain;[apply rev;exact xx|].
  eapply chain;[exact rec|exact yy].
Qed.

Definition triangular (n r:nat) (v e:matrix) (b:dual) :=
  (forall i j,(i<=n)%nat -> (j<n)%nat ->
    same 20 (score r v e b i j) (diag 4 i j)) /\
  (score r v e b n n) mod 262144<>0.

Lemma pivot a x y (m:a mod 262144<>0) (h:same 20 (a*x) (a*y)) : same 3 x y.
Proof.
  assert (miss:~(PolynomialRows.bits 18|a)).
  { change (~(262144|a)). intro bad. apply Z.mod_divide in bad;lia. }
  destruct (SplitRows.far _ a miss) as [nz lim].
  apply (SplitRows.strip a (x-y) 3 20 nz ltac:(lia)).
  rewrite Z.mul_sub_distr_l. exact h.
Qed.

Lemma read_last n r v e b x y (d:triangular n r v e b)
    (h:matches_rows (S n) r 20 v e x y) i (hi:(i<=n)%nat) :
  let w:=score r v e b i n in let g:=if Nat.ltb i n then 4 else 0 in
  same 20 (g*x i+w*x n) (g*y i+w*y n).
Proof.
  intros w g. pose proof (recover (S n) r 20 v e b x y h i) as rec.
  assert (one:forall z:vec, same 20 (dot (S n) (score r v e b i) z) (g*z i+w*z n)).
  { intro z. unfold dot. cbn [sum]. apply plus;[|apply refl].
    pose proof (axis n 20 (score r v e b i) 4 i z (fun j hj=>proj1 d i j hi hj)) as ax.
    unfold g. destruct (Nat.ltb i n);[exact ax|now rewrite Z.mul_0_l]. }
  eapply chain;[apply rev;apply one|]. eapply chain;[exact rec|apply one].
Qed.

Theorem corner n r v e b (d:triangular n r v e b) : recoverable (S n) r 20 v e.
Proof.
  intros x y _ _ h i m.
  pose proof (read_last _ _ _ _ _ _ _ d h n (le_n n)) as last.
  cbv zeta in last. rewrite Nat.ltb_irrefl,!Z.mul_0_l,!Z.add_0_l in last.
  pose proof (pivot _ _ _ (proj2 d) last) as lead.
  pose proof (read_last _ _ _ _ _ _ _ d h i ltac:(lia)) as eq.
  destruct (Nat.eq_dec i n) as [->|sm].
  - pose proof (lower 1 3 _ _ ltac:(lia) lead) as z.
    apply mod_iff in z;[exact z|lia].
  - cbv zeta in eq. rewrite (proj2 (Nat.ltb_lt i n) ltac:(lia)) in eq.
    apply (low_result 2 _ _ ltac:(lia)).
    apply (lower 3 20 _ _ ltac:(lia)) in eq.
    pose proof (mul 3 (score r v e b i n) _ _ _ (refl _ _) lead) as both.
    unfold same in *. replace (2^2*x i-2^2*y i) with
      ((4*x i+score r v e b i n*x n-(4*y i+score r v e b i n*y n))-
       (score r v e b i n*x n-score r v e b i n*y n)) by ring.
    now apply Z.divide_sub_r.
Qed.
