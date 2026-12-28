import Invoice

open RunNames LineItems EveryQuote DecisionTime SlotRepair WarningFile

def Enough : Bool → Mark → Prop :=
fun mode ask => allN (fun k => allN (fun n => allMap (fun w =>
   implies (allN (fun z => implies (Wanted z)
      (implies (eqB (ask z) lit) (Reach k n w mode z)))) (EveryCode k n w mode))))

def MustAsk : Bool → Mark → Prop :=
fun mode ask => both (eqB (ask Seven) lit) (both (eqB (ask Nine) lit)
   (implies (eqB mode lit) (eqB (ask two) lit)))

def KeyLaw : Prop :=
allB (fun mode => eachMark (fun ask => iffP (Enough mode ask) (MustAsk mode ask)))

private theorem cannot_skip {k n w mode hit z} (t : SoundList k n w mode hit)
    (v : Wanted z) (gap : hit z=false)
    (others : allTests 16 (fun i => sameN i six || sameN i z || hit i)=true)
    {ask : Mark} (policy : Enough mode ask) : ask z=true := by
  cases e : ask z with
  | true => rfl
  | false =>
    have all : EveryCode k n w mode := by
      apply policy
      rintro i ⟨l,g⟩ y
      apply (t i l).mpr
      have ne : i≠z := fun h => by subst i;exact Bool.noConfusion (Eq.trans e.symm y : false=true)
      have checked : ∀m,∀p : Mark, allTests m p=true → ∀j,j<m → p j=true := by
        intro m p
        induction m with
        | zero => intro _ _ l;omega
        | succ m ih =>
          intro yes j h
          obtain ⟨u,b⟩ := (Bool.and_eq_true _ _).mp yes
          by_cases q : j=m
          · subst j;exact b
          · exact ih u j (by omega)
      have a := checked 16 _ others i l
      change i≠six at g
      simpa [sameN,ne,g] using a
    have bad : hit z=true := (t z v.1).mp ((all z).mpr v)
    exact Bool.noConfusion (gap.symm.trans bad)

theorem key_law : KeyLaw := by
  intro mode ask
  have a : Wanted two := ⟨by change 2<16;decide,by change (2:Nat)≠6;decide⟩
  have b : Wanted Seven := ⟨by change 7<16;decide,by change (7:Nat)≠6;decide⟩
  have c : Wanted Nine := ⟨by change 9<16;decide,by change (9:Nat)≠6;decide⟩
  constructor
  · intro h
    cases mode with
    | true =>
      exact ⟨cannot_skip closure_1 b rfl rfl h,cannot_skip closure_2 c rfl rfl h,
        fun _ => cannot_skip closure_0 a rfl rfl h⟩
    | false =>
      exact ⟨cannot_skip closure_3 b rfl rfl h,cannot_skip closure_4 c rfl rfl h,
        fun e => Bool.noConfusion (show false=true from e)⟩
  · rintro ⟨x,y,z⟩ k n w haveAll
    cases mode with
    | true =>
      exact (gate_law _ _ _ _).mpr ⟨haveAll _ a (z rfl),haveAll _ b x,haveAll _ c y⟩
    | false =>
      exact (WarningFile.pair_law _ _ _).mpr ⟨haveAll _ b x,haveAll _ c y⟩
