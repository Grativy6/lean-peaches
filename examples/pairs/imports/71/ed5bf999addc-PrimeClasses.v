From Stdlib Require Import List Arith PeanoNat Bool Lia.
Require Import FirstCatch PrimeWalk.
Import ListNotations.

(* Mark entries divisible by a prime. The proof below peels off one
   base-p digit at a time, using the lemma from Room B's #070. *)
Fixpoint marked k n p i :=
  match k with
  | 0 => false
  | S k' =>
     if n <? p then false
     else if i <? p then (n mod p) <? i
     else if (n mod p) <? (i mod p) then true
          else marked k' (n/p) p (i/p)
  end.
Definition tick n p := marked 10 n p.

Lemma below p n r (pr:D.prime p) (lo:n<p) :
    Nat.divide p (B.bin n r) <-> n<r.
Proof.
  split.
  - intro h;destruct (le_dec r n);[exfalso;exact (cannot p n r pr lo l h)|lia].
  - intro hi;rewrite B.out by lia;apply Nat.divide_0_r.
Qed.
Lemma dropDigit k n p i (h:n<2^k) (pr:D.prime p) (lo:i<=n) :
   marked k n p i=true <-> Nat.divide p (B.bin n i).
Proof.
  revert n i h lo. induction k as [|k IH];intros n i h lo.
  - change (n<1) in h. replace i with 0 by lia. rewrite B.left.
    split;[discriminate|intro z;exfalso;exact (B.noUnit p pr z)].
  - pose proof (proj1 pr) as gt.
    cbn [marked]. destruct (Nat.ltb_spec n p) as [a|a].
    + rewrite below by easy;intuition discriminate || lia.
    + pose proof (Nat.mod_upper_bound n p ltac:(lia)) as small.
      destruct (Nat.ltb_spec i p) as [b|b].
      * pose proof (B.digit p n 0 i pr b) as E.
        rewrite Nat.mul_0_l,Nat.add_0_l,B.left in E.
        rewrite E,Nat.ltb_lt,(below p _ _ pr small). pose proof (B.noUnit p pr);tauto.
      * pose proof (B.digit p n (i/p) (i mod p) pr (Nat.mod_upper_bound i p ltac:(lia))) as E.
        replace (i/p*p+i mod p) with i in E by (pose proof (Nat.div_mod i p ltac:(lia));nia).
        rewrite E,(below p _ _ pr small).
        destruct (Nat.ltb_spec (n mod p) (i mod p));[tauto|].
        rewrite IH;[intuition lia|rewrite Nat.pow_succ_r' in h;
          pose proof (Nat.div_mod n p ltac:(lia));nia|apply Nat.Div0.div_le_mono;lia].
Qed.
Lemma tested n p i (small:n<=820) (pr:D.prime p) (cap:i<=n) :
    tick n p i=true <-> Nat.divide p (B.bin n i).
Proof. unfold tick;apply dropDigit;[change (n<1024);lia|easy|easy]. Qed.

Definition bucket := (list nat*list nat)%type.
Definition addPrime p (q:bucket) := (p::fst q,snd q).
Fixpoint collect n ps (xs:list nat) : list bucket :=
  match xs with
  | [] => []
  | _::_ =>
    match ps with
    | [] => [([],xs)]
    | p::rest =>
      let split := partition (tick n p) xs in
      map (addPrime p) (collect n rest (fst split)) ++ collect n rest (snd split)
    end
  end.
Definition inside n := seq 1 (n-1).
Definition classes n ps := collect n ps (inside n).

Definition occurs p := existsb (Nat.eqb p).
Lemma membership p xs : occurs p xs=true <-> In p xs.
Proof.
  unfold occurs;rewrite existsb_exists.
  split;[intros [q [m eq]];apply Nat.eqb_eq in eq;subst;easy|].
  intro h;exists p;split;[easy|apply Nat.eqb_refl].
Qed.
Definition missedAt C p :=
   flat_map (fun z:bucket => if occurs p (fst z) then [] else snd z) C.

Fixpoint every {A:Type} (f:A->bool) l := match l with
  | [] => true | x::xs => if f x then every f xs else false end.
Lemma each_true {A:Type} (f:A->bool) l :
    every f l=true <-> forall x,In x l -> f x=true.
Proof.
  induction l;cbn [every In];[tauto|].
  destruct (f a) eqn:E;[rewrite IHl;firstorder congruence|].
  split;[discriminate|intro H;specialize (H a (or_introl eq_refl));congruence].
Qed.
Definition assign n (table:list (nat*list nat)) p :=
  find (fun w => every (fun i=>negb (tick n p i)) (snd w)) table.
Definition table ps C := map (fun q=>(q, missedAt C q)) ps.
Definition limitPrimes :=
  [811;809;797;787;773;769;761;757;751;743;739;733;727;719;709;701;
   691;683;677;673;661;659;653;647;643;641;631;619;617;613;607;601;
   599;593;587;577;571;569;563;557;547;541;523;521;509;503;499;491;
   487;479;467;463;461;457;449;443;439;433;431;421;419;409;401;397;
   389;383;379;373;367;359;353;349;347;337;331;317;313;311;307;293;
   283;281;277;271;269;263;257;251;241;239;233;229;227;223;211;199;
   197;193;191;181;179;173;167;163;157;151;149;139;137;131;127;113;
   109;107;103;101;97;89;83;79;73;71;67;61;59;53;47;43;
   41;37;31;29;23;19;17;13;11;7;5;3;2].
Definition poolUsing (P:list nat) n ps C :=
 let t:=table ps C in
 negb (length ps=?0) && forallb (fun p=>occurs p P) ps &&
 every (fun p=> if n <? p then true else
               match assign n t p with Some _=>true | None=>false end) P.
Definition checkPool := poolUsing limitPrimes.

Definition signature n ps i := filter (fun p=>tick n p i) ps.
Lemma inside_iff n i : In i (inside n) <-> B.inside n i.
Proof. unfold inside,B.inside;rewrite in_seq;lia. Qed.

Lemma grouped n ps xs i (h:In i xs) : exists z,
   In z (collect n ps xs) /\ In i (snd z) /\ fst z=signature n ps i.
Proof.
  revert xs h. induction ps as [|p ps IH];intros [|x xs] h;try easy.
  - exists ([],x::xs);split;[left;easy|easy].
  - cbn [collect];rewrite partition_as_filter;cbn [fst snd].
    unfold signature;cbn [filter]. destruct (tick n p i) eqn:E.
    + destruct (IH (filter (tick n p) (x::xs)) ltac:(apply filter_In;easy)) as [z [a [b e]]].
      exists (addPrime p z);split;[apply in_or_app;left;apply in_map;exact a|].
      cbn [addPrime fst snd];now rewrite e.
    + destruct (IH (filter (fun y=>negb (tick n p y)) (x::xs))
        ltac:(apply filter_In;rewrite E;easy)) as [z [a [b e]]].
      exists z;split;[apply in_or_app;right;exact a|easy].
Qed.

Lemma recorded n ps p i (h:B.inside n i)
    (miss:~In p (signature n ps i)) : In i (missedAt (classes n ps) p).
Proof.
  destruct (grouped n ps _ i (proj2 (inside_iff _ _) h)) as [z [m [has key]]].
  unfold missedAt;apply in_flat_map;exists z;split;[easy|].
  rewrite key. destruct (occurs p (signature n ps i)) eqn:E;[apply membership in E;easy|easy].
Qed.

Definition reduction n ps (f:nat->nat) :=
  (forall q,In q ps -> D.prime q) /\
  (forall p, In (f p) ps) /\
  (forall p i, D.prime p -> B.inside n i -> Nat.divide p (B.bin n i) ->
                              Nat.divide (f p) (B.bin n i)).

Lemma limit_ok q : In q limitPrimes <-> D.prime q /\ q<=820.
Proof. assert (E:limitPrimes=primes 820) by (vm_compute;reflexivity).
  rewrite E;apply prime_in. Qed.
Local Opaque limitPrimes.

Theorem pool_using P (lim:forall q,In q P <-> D.prime q /\ q<=820) n ps
    (small:n<=820) (test:poolUsing P n ps (classes n ps)=true) :
    exists f,reduction n ps f.
Proof.
  unfold poolUsing in test.
  rewrite !andb_true_iff,negb_true_iff,Nat.eqb_neq,forallb_forall,each_true in test.
  destruct test as [[non primesOK] dom].
  set (C:=classes n ps).
  assert (m:In (hd 0 ps) ps) by (destruct ps;[easy|left;easy]).
  assert (valid:forall q,In q ps -> D.prime q).
  { intros q Q. specialize (primesOK q Q). apply membership in primesOK.
    exact (proj1 (proj1 (lim q) primesOK)). }
  set (t:=table ps C).
  set (f:=fun p=>match assign n t p with Some w=>fst w | None=>hd 0 ps end).
  assert (mem:forall p,In (f p) ps).
  { intro p;unfold f;destruct (assign n t p) as [w|] eqn:E;[|easy].
    apply find_some in E. destruct E as [E _];apply in_map_iff in E.
    destruct E as [q [<- hit]];easy. }
  exists f;split;[easy|split;[easy|]].
  intros p i pr cap h.
  assert (bound:p<=n).
  { destruct (le_dec p n);[easy|]. unfold B.inside in cap. exfalso;apply (cannot p n i pr);auto;lia. }
  specialize (dom p ltac:(apply (proj2 (lim p));split;easy || lia)).
  rewrite (proj2 (Nat.ltb_ge n p) bound) in dom. fold C t in dom.
  assert (pq:=valid _ (mem p)).
  unfold f in *. destruct (assign n t p) as [w|] eqn:E;[|discriminate].
  apply find_some in E. destruct E as [E T];apply in_map_iff in E.
  destruct E as [q [<- Q]]. cbn [fst snd] in T,pq |- *.
  apply (tested n q i small pq (Nat.lt_le_incl _ _ (proj2 cap))).
  destruct (tick n q i) eqn:b;[easy|].
  assert (no:~In q (signature n ps i)) by
    (intro a;apply filter_In in a;rewrite b in a;easy).
  rewrite each_true in T.
  specialize (T i (recorded n ps q i cap no)).
  rewrite (proj2 (tested n p i small pr (Nat.lt_le_incl _ _ (proj2 cap))) h) in T;easy.
Qed.

Definition pool_ok := pool_using limitPrimes limit_ok.

Lemma transferred n ps f (red:reduction n ps f) k D0 (h:B.serves n k D0) :
    B.serves n k (map f D0).
Proof.
  destruct red as [ok [mem moves]].
  intros I cap bad. destruct (h I cap bad) as [p [m [pr dvd]]].
  exists (f p);split;[apply in_map;easy|split;[auto|]].
  apply B.common;intros i u. apply moves;[easy|apply (proj2 cap);easy|].
  exact (proj1 (B.common n I p) dvd i u).
Qed.
Lemma insidePool n ps f (red:reduction n ps f) k I (valid:B.valid n k I)
    (bad:B.value n I<>1) : exists p,In p ps /\ Nat.divide p (B.value n I).
Proof.
  assert (X:exists p,D.prime p /\ Nat.divide p (B.value n I)).
  { destruct (Nat.eq_dec (B.value n I) 0) as [E|E].
    - exists 2;split;[exact D.prime2|rewrite E;apply Nat.divide_0_r].
    - apply D.prime_factor;lia. }
  destruct red as [_ [maps moves]];destruct X as [p [pr d]].
  exists (f p);split;[apply maps|]. apply B.common;intros i hi.
  apply moves;[easy|apply (proj2 valid);easy|exact (proj1 (B.common n I p) d i hi)].
Qed.
