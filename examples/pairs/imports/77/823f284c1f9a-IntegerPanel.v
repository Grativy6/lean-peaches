From Stdlib Require Import ZArith Lia Bool.
Local Open Scope Z_scope.
Definition Col := (Z*Z*Z)%type.
Definition v0 (u:Col) := fst (fst u).
Definition v1 (u:Col) := v0 u +17*snd (fst u).
Definition v2 (u:Col) := v0 u+34*snd (fst u)+578*snd u.
Definition first (u v:Col) := v0 u + 306*v0 v.
Definition second (u v:Col) := v1 u +595*v1 v.
Definition last (down:bool) (u v:Col) := v2 u + (if down then -17 else 17)*v2 v.
Definition allow (x y:bool) (u v:Col) :=
  (x=true -> first u v=0) /\ (y=true -> second u v=0).
Definition pivot (permit:Col->Col->Prop) (f:Col->Col->Z) (n:nat) :=
  (forall u v,permit u v -> (17^Z.of_nat n | f u v)) /\
  (exists u v,permit u v /\ ~(17^Z.of_nat (S n) | f u v)).
Definition bit (x:bool) := if x then 1%nat else 0%nat.
Definition exp (x y down:bool) :=
  if down then Nat.min (bit x + bit y) 1 else (bit x + bit y)%nat.

Lemma unit n : (1|n).
Proof. exists n. ring. Qed.
Ltac fail_dvd :=
  match goal with |- ~(?a|?b) =>
    let x:=eval vm_compute in a in let y:=eval vm_compute in b in
    change (~(x|y)); intros [k h];lia
  end.
Lemma first_cost : pivot (fun _ _=>True) first 0.
Proof.
 split;[intros;apply unit|]. exists (1,0,0),(0,0,0). split; [auto|fail_dvd].
Qed.
Lemma second_cost x : pivot (fun a b=>x=true -> first a b=0) second (bit x).
Proof.
 destruct x;split.
 - intros u v h. specialize (h eq_refl). change (17|second u v).
   exists (snd (fst u)+17*v0 v+595*snd (fst v)).
   unfold first,second,v1 in *. lia.
 - exists (0,1,0),(0,0,0). split;[intros;reflexivity|fail_dvd].
 - intros;apply unit.
 - exists (1,0,0),(0,0,0). split; [discriminate|fail_dvd].
Qed.
Lemma first17 down u v : first u v=0 -> (17|last down u v).
Proof.
 intro h. exists (2*snd (fst u)+34*snd u-18*v0 v+(if down then -1 else 1)*v2 v).
 unfold first in h. unfold last. unfold v2. destruct down;lia.
Qed.
Lemma second17 down u v : second u v=0 -> (17|last down u v).
Proof.
 intro h. exists (snd (fst u)+34*snd u-35*v1 v+(if down then -1 else 1)*v2 v).
 unfold second in h. unfold last,v2,v1 in *. destruct down;lia.
Qed.
Lemma both289 u v : first u v=0 -> second u v=0 -> (289|last false u v).
Proof.
 intros a b. exists (2*snd u-3*v0 v-68*snd (fst v)+34*snd v).
 unfold last. cbn [Bool.eqb]. unfold first,second,v1,v2 in *. lia.
Qed.

Lemma last_cost x y down : pivot (allow x y) (last down) (exp x y down).
Proof.
 split.
 - intros u v [a b]. destruct x,y,down;
   solve [apply unit|apply both289;auto|apply first17;auto|apply second17;auto].
 - destruct x,y.
   + destruct down.
     * exists (-612,-34,3),(2,0,0). split;[split;intros;reflexivity|fail_dvd].
     * exists (0,0,1),(0,0,0). split;[split;intros;reflexivity|fail_dvd].
   + exists (0,1,0),(0,0,0). split; [split;[intros;reflexivity|discriminate]|destruct down;fail_dvd].
   + exists (-17,1,0),(0,0,0). split; [split;[discriminate|intros;reflexivity]|destruct down;fail_dvd].
   + exists (1,0,0),(0,0,0). split; [split;discriminate|destruct down;fail_dvd].
Qed.

Lemma actual :
  first (-612,-34,3) (2,0,0)=0 /\ second (-612,-34,3) (2,0,0)=0 /\
  last false (-612,-34,3) (2,0,0)=0 /\ last true (-612,-34,3) (2,0,0)= -68.
Proof. repeat split;reflexivity. Qed.

Definition fresh (down:bool) (u v:Col) := v2 u+(if down then -1 else 1)*v2 v.
Definition changed (u v:Col) := v0 u+18*v0 v=0.
Lemma rescaled : pivot changed (fresh false) 1 /\ pivot changed (fresh true) 0.
Proof.
 split;split.
 - intros u v h. change (17 | v2 u+1*v2 v).
   exists (2*snd (fst u)+34*snd u-v0 v+2*snd (fst v)+34*snd v).
   unfold changed,v2 in *. lia.
 - exists (0,1,0),(0,0,0). split; [reflexivity|fail_dvd].
 - intros;apply unit.
 - exists (-18,0,0),(1,0,0). split;[reflexivity|fail_dvd].
Qed.

Local Close Scope Z_scope.
Definition score x y w down :=
  289 * bit x * 0 + 17 * bit y * bit x + bit w * exp x y down.
Definition scalar x y w := 17 * bit x * bit y + bit w * (bit x + bit y).
Definition full x y w := bit x * bit y * bit w.
Lemma complete x y w : score x y w false=scalar x y w /\ score x y w true+full x y w=scalar x y w.
Proof. destruct x,y,w;split;reflexivity. Qed.
Lemma clash x y w : score x y w false=score x y w true <-> ~(x=true /\ y=true /\ w=true).
Proof. destruct x,y,w;vm_compute;intuition discriminate. Qed.
Lemma values : score true true true false=19 /\ score true true true true=18.
Proof. split;reflexivity. Qed.

Local Open Scope Z_scope.
Definition freshMiddle (u v:Col) := v1 u+35*v1 v.
Definition bothChanged (u v:Col) := changed u v /\ freshMiddle u v=0.
Lemma beyond :
  pivot changed freshMiddle 1 /\ pivot bothChanged (fresh false) 1 /\
  pivot bothChanged (fresh true) 0.
Proof.
 split;[|split];split.
 - intros u v h. change (17 | v1 u+35*v1 v).
   exists (snd (fst u)+v0 v+35*snd (fst v)). unfold changed,v1 in *. lia.
 - exists (0,1,0),(0,0,0). split;[reflexivity|fail_dvd].
 - intros u v h. exact (proj1 (proj1 rescaled) u v (proj1 h)).
 - exists (-18,-1,0),(1,0,0). split;[split;reflexivity|fail_dvd].
 - intros;apply unit.
 - exists (-18,-1,0),(1,0,0). split;[split;reflexivity|fail_dvd].
Qed.
Lemma after_numbers : bothChanged (-18,-1,0) (1,0,0) /\
    fresh false (-18,-1,0) (1,0,0)= -51 /\ fresh true (-18,-1,0) (1,0,0)= -53.
Proof. repeat split;reflexivity. Qed.
