import LowNumbers
import OddTables

namespace Window.Growing
open Window.K Window.Warning Window.Meters

set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 5000
set_option Elab.async false

def startA := 456109440139776983982819606538734847109396407200692449
def startB := 469474466890083391137189265517930803544114933894656186

def farA := 456109440139776983982819606538734847109468092035393365
def farB := 469474466890083391137189265517930803544169481231130892
def farC := 469474466892517312802037171625325127368965683314425877

def tableA := combine three 128 562875865899008 71485234969173889 oldTable low3
def tableC := combine four (2^96) 526552450915207056913613308345318080010780672
  766720545870102753299686647082395917180993537 plus29 low92

theorem latestA : delayed (three*128) startA farA tableA=true := by decide +kernel
theorem latestB : delayed three startB farB newTable=true := by decide +kernel
theorem latestC : delayed (four*2^96) startB farC tableC=true := by decide +kernel

theorem table_size :
    oldTable.length=72 ∧ newTable.length=24 ∧ plus29.length=48 ∧
      tableA.length=2880 ∧ tableC.length=2112 := by decide +kernel

theorem fail_old (n : ℕ) : ¬ Echo 24 (2^3*three) 128 n 4199 := by
  intro h
  have a := old_places (h.2.2.2.2.2.1.of_dvd (dvd_mul_left _ _))
  have c := low_list (pay_low h (by decide))
  rw [at_three_bits,show 2^((24:ℕ).log2+3)=128 by decide] at c
  have e := listed_joint (by decide +kernel) (by decide) (by decide)
    (by unfold Weights;decide +kernel : Weights three 128 562875865899008 71485234969173889) a c
  exact no_room (by decide +kernel) h e (by decide +kernel : crossesAt 4199 128 startA farA=true) latestA

theorem fail_new (n : ℕ) : ¬ Echo 24 (2^0*three) 129 n 4200 := by
  intro h
  have a := new_places (h.2.2.2.2.2.1.of_dvd (dvd_mul_left _ _))
  exact no_room (by decide +kernel) h a (by decide +kernel : crossesAt 4200 129 startB farB=true) latestB

theorem fail_four (n : ℕ) : ¬ Echo 24 (2^92*four) 33 n 4200 := by
  intro h
  have a := add_places (h.2.2.2.2.2.1.of_dvd (dvd_mul_left _ _))
  have c := low_list (pay_low h (by decide))
  rw [at_ninety_two,show (24:ℕ).log2+92=96 by decide] at c
  have e := listed_joint (by decide +kernel) (by decide) (by decide)
    (by unfold Weights;decide +kernel : Weights four (2^96)
      526552450915207056913613308345318080010780672
      766720545870102753299686647082395917180993537) a c
  exact no_room (by decide +kernel) h e (by decide +kernel : crossesAt 4200 33 startB farC=true) latestC

end Window.Growing
