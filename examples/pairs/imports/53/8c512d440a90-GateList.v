(* Build the whole finite test, including the upper-neighbor multiplier.
   One copy of the earlier period suffices in all the nonzero gcd tests. *)
From Stdlib Require Import List Arith ZArith Lia Bool.
Require Import ResidueRow LabelProgram IntegerShifts OneFactor NeighborData SightLine OddDescent.
Import ListNotations.
Local Open Scope Z_scope.

Definition forbidden a :=
  match a with 1%nat=>127*8191 | 2%nat=>8191 | _=>1 end.
Definition goal a s r :=
  match a with
  | 1%nat => (s=?1) && (r=?1)
  | 2%nat => ((s=?2)||(s=?10)) && (r=?2)
  | 3%nat => (s=?3) && ((r=?3)||(r=?6033))
  | _ => (s=?1) && (r=?33)
  end.
Definition factorList a :=
  match a with 1%nat=>[1;7]|2%nat=>[1;3;7;21]|_=>[1;7;49] end.
Definition options a s r := map (fun x=>fixed s r*x) (factorList a).
Definition admits s r c := (Z.gcd c (16*6435) =? fixed s r).
Definition gap a c d := Z.gcd (c+1-d) (sample (d-1)-two a).
Definition checkPair a s r c d :=
  implb ((cap a mod c =? 0) && (upperCap a mod d =? 0) && (Z.gcd c d =? 1) &&
     admits s r c && admits (s+1) (r+1) d)
     ((0 <? gap a c d) && (full*forbidden a mod gap a c d =? 0)).
Definition reject a s r :=
  if Nat.eqb a 32 then negb (admits s r 33 && admits (s+1) (r+1) 34)
  else forallb (fun c=>forallb (checkPair a s r c) (options a (s+1) (r+1))) (options a s r).
Definition answers a s r :=
  (goal a s r || (Nat.eqb a 2 && (2 <? r mod 5))) || reject a s r.

Definition left a s := map (fun j=>lit (highDigits (seed s-j))) (shifts a).
Definition right a r := map (fun j=>lit (Z.gcd (r-j) 6435)) (shifts a).
Fixpoint equal (xs ys:list bool) :=
  match xs,ys with
  | [],[]=>true
  | x::tx,y::ty=>Bool.eqb x y && equal tx ty
  | _,_=>false end.
Definition codes a := map (fun s=>(s,left a s)) addresses.
Definition table a :=
  let words:=codes a in
  forallb (fun i=>let r:=Z.of_nat i in let w:=right a r in
    forallb (fun item=>if equal (snd item) w then answers a (fst item) r else true) words)
    (seq 0 (Z.to_nat 6435)).
Lemma self xs : equal xs xs=true.
Proof. induction xs;[reflexivity|destruct a;cbn;exact IHxs]. Qed.
Lemma read a s r (all:table a=true) (i:In s addresses) (j:0<=r<6435)
    (agree:matches a s r) : answers a s r=true.
Proof.
  assert (eq:left a s=right a r) by (apply map_ext_in;exact agree).
  unfold table in all. cbv zeta in all.
  rewrite forallb_forall in all;specialize (all (Z.to_nat r) ltac:(apply in_seq;rewrite Nat.add_0_l;lia)).
  rewrite Z2Nat.id,forallb_forall in all by lia.
  assert (p:In (s,left a s) (codes a)).
  { unfold codes;apply in_map_iff;exists s;auto. }
  specialize (all _ p). cbn [snd fst] in all. rewrite eq,self in all. exact all.
Qed.
Lemma lift_candidate a c (low:(1<=a<=3)%nat) (pos:0<c) (dv:(c|cap a)) :
   In (c / Z.gcd c (16*6435)) (factorList a).
Proof.
  pose proof (gcd_positive c (16*6435) ltac:(lia)) as gp.
  set (g:=Z.gcd c (16*6435)) in *.
  assert (eq:c=g*(c/g)) by (apply Z.div_exact;[lia|apply Z.mod_divide;[lia|apply Z.gcd_divide_l]]).
  assert (rem:(c/g|7*reserve a)).
  { apply (remove_gcd c _ (16*6435) pos).
    replace (16*6435*(7*reserve a)) with (cap a) by (unfold cap;ring). exact dv. }
  assert (price:0<7*reserve a<=49).
  { assert ((a=1 \/ a=2 \/ a=3)%nat) as [-> | [-> | ->]] by lia;vm_compute;split;discriminate || reflexivity. }
  pose proof (Z.divide_pos_le _ _ (proj1 price) rem).
  assert (positive:0<c/g) by nia.
  assert (test:forallb (fun v=>let x:=Z.succ (Z.of_nat v) in
      implb (7*reserve a mod x =? 0) (existsb (Z.eqb x) (factorList a))) (seq 0 49)=true).
  { assert ((a=1 \/ a=2 \/ a=3)%nat) as [-> | [-> | ->]] by lia;vm_compute;reflexivity. }
  rewrite forallb_forall in test;specialize (test (Z.to_nat (c/g-1)) ltac:(apply in_seq;lia)).
  cbv zeta in test;replace (Z.succ (Z.of_nat (Z.to_nat (c/g-1)))) with (c/g) in test by lia.
  apply Z.mod_divide in rem;[|lia]. rewrite rem,Z.eqb_refl in test;cbn [implb] in test.
  apply existsb_exists in test as [x [mem same]]. apply Z.eqb_eq in same;now rewrite same.
Qed.
