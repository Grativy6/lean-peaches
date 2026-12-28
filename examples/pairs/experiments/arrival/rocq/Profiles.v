From Stdlib Require Import ZArith List Bool Lia.
Require Import SevenDesk Damage.
Import ListNotations.
Open Scope nat_scope.

Definition cheap k (a b c d:Z):=
 (a+b+c+d=0 /\ Z.abs a+Z.abs b+Z.abs c+Z.abs d<=2*Z.of_nat k)%Z.
Definition allowed k (g:row):=exists a b c d,cheap k a b c d /\ g=mark a b c d.
Definition fits k gs:=forall g,In g gs->allowed k g.
Definition miss (g:row) (i j:site):nat:=if Z.eq_dec (g i) (g j) then 1 else 0.
Fixpoint lost (i j:site) (gs:list row) :=
 match gs with []=>0|g::l=>miss g i j+lost i j l end.
Definition Safe k n m gs:=fits k gs /\ length gs=n /\ forall i j,i<>j->lost i j gs<=m.
Definition load (g:row) :=
 change (g ab) (g p) + change (g ac) (g p) + change (g ad) (g p) +
 change (g bc) (g p) + change (g bd) (g p) + change (g cd) (g p).

Inductive Color:=K0|K1|K2|K3|K4|K5.
Definition colors:=[K0;K1;K2;K3;K4;K5].
Lemma listed j:In j colors.
Proof. destruct j;cbn;tauto. Qed.
Definition node (i j:Color):site*site:=
 match i,j with
 | K0,K1 | K1,K0 => (cd,p)
 | K0,K2 | K2,K0 => (bc,p)
 | K0,K3 | K3,K0 => (ac,cd)
 | K0,K4 | K4,K0 => (bc,cd)
 | K0,K5 | K5,K0 => (ac,p)
 | K1,K2 | K2,K1 => (bd,p)
 | K1,K3 | K3,K1 => (bd,cd)
 | K1,K4 | K4,K1 => (ad,cd)
 | K1,K5 | K5,K1 => (ad,p)
 | K2,K3 | K3,K2 => (ab,bd)
 | K2,K4 | K4,K2 => (ab,bc)
 | K2,K5 | K5,K2 => (ab,p)
 | K3,K4 | K4,K3 => (ab,cd)
 | K3,K5 | K5,K3 => (ab,ac)
 | _,_=> (ab,ad)
 end.
Definition edge i j:=lost (fst(node i j)) (snd(node i j)).
Definition star (g:row):=exists i,forall j,i<>j->miss g (fst(node i j)) (snd(node i j))=1.
Definition first (g:row):= miss g bc bd + miss g ab p + miss g ac ad.
Definition second (g:row):=miss g ab cd + miss g ac bd + miss g ad bc.
Definition third (g:row):=miss g cd p + miss g ac bc + miss g ad bd.
Definition triangle (g:row):=2<=first g \/ 2<=second g \/ 2<=third g.

Definition axis k:=map(fun i=>(Z.of_nat i-Z.of_nat k)%Z)(seq 0 (2*k+1)).
Lemma range k (a:Z) (lo:(-Z.of_nat k<=a)%Z)(hi:(a<=Z.of_nat k)%Z):In a (axis k).
Proof.
 apply in_map_iff. exists(Z.to_nat(a+Z.of_nat k)). split;[lia|apply in_seq;lia].
Qed.
Definition table k (test:row->bool):=
 forallb(fun a=>forallb(fun b=>forallb(fun c=>
   let d:=(-(a+b+c))%Z in
   if Z.leb (Z.abs a+Z.abs b+Z.abs c+Z.abs d) (2*Z.of_nat k) then test(mark a b c d)
   else true)(axis k))(axis k))(axis k).

Lemma totalBox k test (ok:table k test=true) g (a:allowed k g): test g=true.
Proof.
 destruct a as [i [j [l [m [[bal cost] ->]]]]].
 unfold table in ok.
 rewrite forallb_forall in ok. specialize(ok i (range k i ltac:(lia) ltac:(lia))).
 rewrite forallb_forall in ok. specialize(ok j (range k j ltac:(lia) ltac:(lia))).
 rewrite forallb_forall in ok. specialize(ok l (range k l ltac:(lia) ltac:(lia))).
 replace (-(i+j+l))%Z with m in ok by lia.
 change ((if Z.leb (Z.abs i+Z.abs j+Z.abs l+Z.abs m)(2*Z.of_nat k)
          then test(mark i j l m) else true)=true)in ok.
 rewrite(proj2 (Z.leb_le _ _) cost)in ok. assumption.
Qed.

Lemma eqColor (i j:Color):{i=j}+{i<>j}.
Proof. decide equality. Defined.
Definition testStar (g:row):=
 existsb(fun i=>forallb (fun j=>if eqColor i j then true else
   Nat.eqb (miss g (fst(node i j)) (snd(node i j))) 1)colors)colors.

Lemma singleRow g (a:allowed 1 g):load g<=1.
Proof.
 pose proof(totalBox 1 (fun g=>Nat.leb (load g) 1) ltac:(vm_compute;reflexivity) _ a)as q.
 apply Nat.leb_le. exact q.
Qed.
Lemma doubleRow g (a:allowed 2 g):star g.
Proof.
 pose proof(totalBox 2 testStar ltac:(vm_compute;reflexivity) _ a)as q.
 unfold testStar in q. rewrite existsb_exists in q. destruct q as [i [_ q]].
 exists i. rewrite forallb_forall in q. intros j ne. specialize(q j (listed j)).
 destruct(eqColor i j);[contradiction|now apply Nat.eqb_eq].
Qed.
Lemma tripleRow g (a:allowed 3 g):triangle g.
Proof.
 pose proof(totalBox 3 (fun g=>Nat.leb 2 (first g)||Nat.leb 2 (second g)||Nat.leb 2 (third g))
  ltac:(vm_compute;reflexivity) _ a)as q.
 rewrite !orb_true_iff,!Nat.leb_le in q. unfold triangle;tauto.
Qed.
Lemma sym i j:node i j=node j i.
Proof. destruct i,j;reflexivity. Qed.
Lemma different i j:fst(node i j)<>snd(node i j).
Proof. destruct i,j;discriminate. Qed.
