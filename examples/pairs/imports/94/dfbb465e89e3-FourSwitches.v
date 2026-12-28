(* Independent evaluation of the census for the sixteen allowances.
   A closing branch contributes one seed if the positive test succeeds.
   Return None on any branch that needs an extension past depth 32. *)
From Stdlib Require Import ZArith PeanoNat Arith Lia Bool List.
Import ListNotations.
Open Scope Z_scope.

Fixpoint along (n:Z) (j:nat) : Z*Z :=
  match j with
  | 0%nat => (1,1)
  | S k => let '(bin,total):=along n k in
           let next:=(bin*(n-Z.of_nat k))/(Z.of_nat j) in
           (next,total+next)
  end.

Definition close k p a r : option Z :=
  let x:=snd (along r k) in
  let diff:=snd (along (r+2^(p+a)) k) - x in
  let j:=Z.log2 (Z.land diff (-diff)) in
  let q:=Z.min (Z.min 32 (2*a+2)) j in
  if (diff mod 2^q =? 0) && negb (x mod 2^q =? 0) then Some 0
  else if (a<=?j) && (j<=?2*a) && (j<=?32) && (diff mod 2^(j+1) =? 2^j) then
    Some (if x mod 2^j =? 0 then 1 else 0)
  else None.

Definition combine (x y:option Z) :=
  match x,y with Some a,Some b=>Some (a+b) | _,_=>None end.

Fixpoint walk k p (fuel:nat) a r :=
  match fuel with
  | 0%nat => close k p a r
  | S m => match close k p a r with
    | None => combine (walk k p m (a+1) r) (walk k p m (a+1) (r+2^(p+a)))
    | Some t => Some t end
  end.

Definition count (k:nat) :=
  let p:=Z.log2 (Z.of_nat k) in
  fold_right combine (Some 0)
    (map (fun i=>walk k p 32 0 (Z.of_nat i)) (seq 0 (Z.to_nat (2^p)))).
Definition estimate (k:nat) :=
  match count k with Some v => Some (Z.to_nat (Z.max 0 (Z.of_nat k-v))) | None=>None end.

Open Scope nat_scope.
Definition actual (t:nat) := estimate (16+2*t)=estimate 16.
Definition check t :=
  match estimate (16+2*t) with
  | Some v=>Nat.eqb v (if t=?15 then 2 else 0)
  | None=>false
  end.
Theorem table : forallb check (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem counts t (h:t<16) : estimate (16+2*t)=Some (if t=?15 then 2 else 0).
Proof.
  pose proof (proj1 (forallb_forall _ _) table t ltac:(apply in_seq;lia)) as p.
  unfold check in p.
  destruct (estimate (16+2*t));[apply Nat.eqb_eq in p;congruence|discriminate].
Qed.

Theorem four t (h:t<16) : actual t <-> t<>15.
Proof.
  unfold actual. rewrite counts by assumption.
  pose proof (counts 0 ltac:(lia)) as first. change (estimate 16=Some 0) in first.
  rewrite first. destruct (Nat.eqb_spec t 15).
  - split;[discriminate|lia].
  - tauto.
Qed.
