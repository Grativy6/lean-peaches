From Stdlib Require Import Arith Bool List.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback.

Definition restore (w:Bits) : Bits := atB w 7 :: firstn 7 w.
Definition possibleIds (w:Bits) : Row :=
  filter (fun i=>mismatch (Protected i) (restore w) <? 3) Universe.
Definition statusId (w:Bits) (p:Row) : nat :=
  match p with
  | []=>0
  | i::r=>match mismatch (Protected i) (restore w) with
    | 0=>1
    | 1=>2
    | _=>match r with []=>3 | _=>4 end
    end
  end.
Definition answers (p q:Row) : History := map (fun i=>map (fun a=>Digit (Rate i a)) q) p.
Definition claim (w:Bits) (n:nat) (p q:Row) (a:History) (v:Row) :=
  length w=8 /\ possibleIds w=p /\ statusId w p=n /\
  Legal q /\ length q=length p-1 /\ CanAsk p q /\ answers p q=a /\ map KeyReply p=v.

Lemma certify (w:Bits) (n:nat) (p q:Row) (a:History) (v:Row)
    (s:length w=8) (h:possibleIds w=p) (b:statusId w p=n)
    (l:forallb (fun j=>andb (1<=?j) (j<=?7)) q=true) (k:length q=length p-1)
    (u:Separates p q=true) (c:answers p q=a) (d:map KeyReply p=v) :
    claim w n p q a v.
Proof.
  refine (conj s (conj h (conj b (conj _ (conj k (conj (proj1 (decision_law _ _) u) (conj c d))))))).
  intros j m. pose proof (proj1 (forallb_forall _ _) l j m) as t.
  rewrite andb_true_iff,!Nat.leb_le in t. exact t.
Qed.
Theorem case_0 : claim [false;true;true;false;true;true;false;false] 4 [0;2;3] [1;2] [[0;1];[1;1];[0;0]] [2;1;0].
Proof. exact (certify [false;true;true;false;true;true;false;false] 4 [0;2;3] [1;2] [[0;1];[1;1];[0;0]] [2;1;0] eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
