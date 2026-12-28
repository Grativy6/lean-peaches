From Stdlib Require Import Arith Arith.Factorial ZArith Lia PeanoNat Bool List.
Require Import SixBinary.
Import ListNotations.
Open Scope Z_scope.

Fixpoint falling k (x:Z) := match k with
| O=>1 | S n=>(x-Z.of_nat n)*falling n x end.
Fixpoint family k (x:Z) := match k with
| O=>1 | S n=>Z.of_nat k*family n x + falling k x end.

Lemma signs k :
    family k (-1)=(if Nat.even k then Z.of_nat (fact k) else 0) /\
    falling k (-1)= (if Nat.even k then Z.of_nat (fact k) else -Z.of_nat (fact k)).
Proof.
  induction k as [|k [a b]];[auto|].
  change (family (S k) (-1)) with (Z.of_nat (S k)*family k (-1)+falling (S k) (-1)).
  change (fact (S k)) with (S k*fact k)%nat.
  rewrite Nat.even_succ,<-Nat.negb_even,Nat2Z.inj_mul,Nat2Z.inj_succ.
  change (falling (S k) (-1)) with ((-1-Z.of_nat k)*falling k (-1)).
  rewrite a,b. destruct (Nat.even k);cbn [negb];split;ring.
Qed.

Definition d (x:Z) := 3*(x*(x-1))^2*(2*x-1)+2.
Definition a (x:Z) := 2027214-816813*x+411390*x^2-283815*x^3+107550*x^4.
Definition b (x:Z) := 111200-393588*x+160833*x^2-87735*x^3+56265*x^4-17925*x^5.
Definition tweak x := 358+221*x+152*x^2-37*x^3+26*x^4-3*x^5.

Theorem identity x : a x*g x+b x*d x=8331256.
Proof. unfold a,b,g,d. ring. Qed.

Theorem reduction x : family 6 x=g x+2*tweak x.
Proof.
  cbn [family falling Z.of_nat Pos.of_succ_nat PosDef.Pos.succ]. unfold g,tweak. ring.
Qed.

(* An independent coefficient check, in ascending order. *)
Fixpoint add (p q:list Z) := match p,q with
| [],_=>q | _,[]=>p | x::xs,y::ys=>(x+y)::add xs ys end.
Fixpoint product (p q:list Z) := match p with
| []=>[] | x::xs=> add (map (Z.mul x) q) (0::product xs q) end.
Fixpoint deriv n p := match p with
| []=>[] | x::xs=> n*x::deriv (n+1) xs end.
Definition poly := [4;2;0;-1;3;-3;1].
Definition eqCert C V := add (product [2027214;-816813;411390;-283815;107550] C)
                    (product [111200;-393588;160833;-87735;56265;-17925] V).

Theorem coefficients : eqCert poly (deriv 1 (tl poly)) =
    [8331256;0;0;0;0;0;0;0;0;0;0].
Proof. vm_compute; reflexivity. Qed.
