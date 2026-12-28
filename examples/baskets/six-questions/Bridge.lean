import Example
namespace SixQuestions
open Overlap Printer RunNames ThirdChoice

def CountLaw : Prop :=
allPlan (fun t => allN (fun m => iffP
  (someSheet (fun f => someSheet (fun g => Guaranteed three t m f g))) (Plenty t m)))

def PublicLaw : Prop :=
allN (fun b => allN (fun k => iffP (announced b (successor k))
  (reserve b (addN (successor k) (successor k)))))

def PrivateLaw : Prop :=
allN (fun b => allN (fun k => iffP (privateChoice b (successor k))
  (reserve b (successor (successor k)))))

def ReleaseLaw : Prop :=
allN (fun b => both (deny (announced b two)) (iffP (privateChoice b two) (leN six b)))

theorem countLaw : CountLaw := cardinal
theorem publicLaw : PublicLaw := posted
theorem privateLaw : PrivateLaw := unmarked
theorem releaseLaw : ReleaseLaw := fun b => ⟨publicTwo b,privateTwo b⟩
end SixQuestions
