(* Read coefficients in ascending order. Split an entire row into its
   even and odd inputs by exact substitution in Z. *)
From Stdlib Require Import List ZArith Lia.
Require Import PolynomialRows.
Import ListNotations.
Open Scope Z_scope.

Fixpoint value (q:list Z) (x:Z) :=
  match q with []=>0 | c::p=>c+x*value p x end.
Fixpoint add (p q:list Z) :=
  match p,q with
  | [],_=>q | _,[]=>p
  | a::u,b::v=>(a+b)::add u v
  end.
Definition multiple (a:Z) := map (Z.mul a).
Definition next (p:list Z) i := add (0::p) (multiple (-Z.of_nat i) p).
Fixpoint coefficients k :=
  match k with
  | O => ([1],[1])
  | S i =>
      let '(p,q):=coefficients i in
      let t:=next p i in (t,add t (multiple (Z.of_nat (S i)) q))
  end.

Lemma add_value p q x : value (add p q) x=value p x+value q x.
Proof.
  revert q. induction p;intros [|b q];cbn [add value];try ring. rewrite IHp;ring.
Qed.
Lemma multiple_value a p x : value (multiple a p) x=a*value p x.
Proof.
  unfold multiple. induction p;cbn [map value];[ring|rewrite IHp;ring].
Qed.
Lemma value_pair k x :
    value (fst (coefficients k)) x=falling k x /\ value (snd (coefficients k)) x=poly k x.
Proof.
  induction k;[cbn [coefficients fst snd falling poly value];split;ring|]. cbn [coefficients].
  destruct (coefficients k) as [f p]. cbn [fst snd] in *.
  destruct IHk as [F P]. unfold next. rewrite !add_value,!multiple_value.
  cbn [value falling poly]. rewrite F,P. split;ring.
Qed.

Fixpoint twin (right:bool) (q:list Z) : list Z :=
  match q with
  | []=>[]
  | c::p=>let h:=twin right p in
    if right then add (c::multiple 2 h) h else (c::multiple 2 h)
  end.

Lemma twin_value right p x :
    value (twin right p) x=value p ((if right then 1 else 0)+2*x).
Proof.
  induction p as [|a p I];[easy|]. destruct right;cbn [twin];try rewrite add_value;
    cbn [value];rewrite multiple_value,I;ring.
Qed.

Require Import SplitRows.

(* flat e stops at e bits. live e contributes a constant number from e
   onward. The addresses themselves can keep moving in a live cell. *)
Inductive tree := flat (e:nat) | live (e:nat) | fork (t u:tree).
Definition high j x := ((x=?0) || Nat.leb j (depth x))%bool.
Definition exact_bit j x := (negb (x=?0) && Nat.eqb j (depth x))%bool.
Fixpoint fits (w p d:nat) (q:list Z) (t:tree) : bool :=
  match t with
  | flat e => match q with
      | a::r => (exact_bit (w+e) a && forallb (high (S (w+e))) r)%bool
      | _ => false end
  | live e => match q with
      | a::b::r => (Nat.leb d (p+e) && high (w+e) a &&
        exact_bit (w+e) b && forallb (high (S (w+e))) r)%bool
      | _ => false end
  | fork s u => (fits w p (S d) (twin false q) s && fits w p (S d) (twin true q) u)%bool
  end.
Definition verify k w p t := fits w p O (snd (coefficients k)) t.
