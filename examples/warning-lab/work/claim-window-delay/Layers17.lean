import ThreeClocks

/- Each step checks the exact degree calculation on the two children of
   every surviving address. Separate kernel calls limit live memory. -/
namespace Window.Delay

theorem layer0 : branches 17 0 = [0] := by
  rfl

theorem layer1 : branches 17 1 = [0,1] := by
  rw [show 1=(0:ℕ)+1 by decide,branches,layer0]
  decide +kernel

theorem layer2 : branches 17 2 = [0,1,2,3] := by
  rw [show 2=(1:ℕ)+1 by decide,branches,layer1]
  decide +kernel

theorem layer3 : branches 17 3 = [0,1,2,3,4,5,6,7] := by
  rw [show 3=(2:ℕ)+1 by decide,branches,layer2]
  decide +kernel

theorem layer4 : branches 17 4 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by
  rw [show 4=(3:ℕ)+1 by decide,branches,layer3]
  decide +kernel

theorem layer5 : branches 17 5 = [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,31] := by
  rw [show 5=(4:ℕ)+1 by decide,branches,layer4]
  decide +kernel

theorem layer6 : branches 17 6 = [2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,35,63] := by
  rw [show 6=(5:ℕ)+1 by decide,branches,layer5]
  decide +kernel

theorem layer7 : branches 17 7 = [4,5,6,7,8,9,10,11,12,13,14,15,16,17,35,66,127] := by
  rw [show 7=(6:ℕ)+1 by decide,branches,layer6]
  decide +kernel

theorem layer8 : branches 17 8 = [4,5,6,7,8,9,10,11,12,13,14,15,16,17,35,194,255] := by
  rw [show 8=(7:ℕ)+1 by decide,branches,layer7]
  decide +kernel

theorem layer9 : branches 17 9 = [6,8,9,10,11,12,13,14,15,16,17,35,194,260,261,263,511] := by
  rw [show 9=(8:ℕ)+1 by decide,branches,layer8]
  decide +kernel

theorem layer10 : branches 17 10 = [6,8,9,10,11,12,13,14,15,16,17,35,260,263,706,773,1023] := by
  rw [show 10=(9:ℕ)+1 by decide,branches,layer9]
  decide +kernel

theorem layer11 : branches 17 11 = [8,9,10,11,12,13,14,15,16,17,35,773,1030,1284,1287,1730,2047] := by
  rw [show 11=(10:ℕ)+1 by decide,branches,layer10]
  decide +kernel

theorem layer12 : branches 17 12 = [8,9,10,11,12,13,14,15,16,17,35,773,1284,3078,3335,3778,4095] := by
  rw [show 12=(11:ℕ)+1 by decide,branches,layer11]
  decide +kernel

theorem layer13 : branches 17 13 = [10,11,12,13,14,15,16,17,35,1284,3078,4104,4105,4869,7431,7874,8191] := by
  rw [show 13=(12:ℕ)+1 by decide,branches,layer12]
  decide +kernel

theorem layer14 : branches 17 14 = [10,12,13,14,15,16,17,35,3078,4104,4105,7874,8203,9476,13061,15623,16383] := by
  rw [show 14=(13:ℕ)+1 by decide,branches,layer13]
  decide +kernel

theorem layer15 : branches 17 15 = [12,13,14,15,16,17,35,3078,4105,8203,13061,15623,16394,20488,24258,25860,32767] := by
  rw [show 15=(14:ℕ)+1 by decide,branches,layer14]
  decide +kernel

theorem layer16 : branches 17 16 = [12,13,14,16,17,35,16394,20488,32783,35846,36873,40971,45829,48391,57026,58628,65535] := by
  rw [show 16=(15:ℕ)+1 by decide,branches,layer15]
  decide +kernel

theorem layer17 : branches 17 17 = [14,16,17,35,16394,35846,40971,45829,57026,58628,65548,65549,86024,98319,102409,113927,131071] := by
  rw [show 17=(16:ℕ)+1 by decide,branches,layer16]
  decide +kernel

theorem layer18 : branches 17 18 = [14,16,17,35,16394,45829,57026,65549,166918,172043,189700,196620,217096,229391,233481,244999,262143] := by
  rw [show 18=(17:ℕ)+1 by decide,branches,layer17]
  decide +kernel

theorem layer19 : branches 17 19 = [16,17,35,45829,57026,217096,233481,262158,278538,327693,429062,434187,451844,458764,491535,507143,524287] := by
  rw [show 19=(18:ℕ)+1 by decide,branches,layer18]
  decide +kernel

theorem layer20 : branches 17 20 = [16,17,35,233481,262158,278538,429062,434187,451844,458764,491535,507143,570117,581314,741384,851981,1048575] := by
  rw [show 20=(19:ℕ)+1 by decide,branches,layer19]
  decide +kernel

theorem layer21 : branches 17 21 = [35,262158,278538,429062,434187,491535,507143,741384,1048592,1048593,1282057,1500420,1507340,1618693,1629890,1900557,2097151] := by
  rw [show 21=(20:ℕ)+1 by decide,branches,layer20]
  decide +kernel

theorem layer22 : branches 17 22 = [35,429062,434187,507143,1629890,2359310,2375690,2588687,2838536,3145744,3145745,3379209,3597572,3604492,3715845,3997709,4194303] := by
  rw [show 22=(21:ℕ)+1 by decide,branches,layer21]
  decide +kernel

theorem layer23 : branches 17 23 = [35,434187,1629890,2359310,2375690,2588687,3379209,3597572,3604492,3715845,3997709,4623366,4701447,7032840,7340048,7340049,8388607] := by
  rw [show 23=(22:ℕ)+1 by decide,branches,layer22]
  decide +kernel

theorem layer24 : branches 17 24 = [35,2359310,2375690,2588687,3379209,3997709,4623366,4701447,7340049,8822795,10018498,11986180,11993100,12104453,15421448,15728656,16777215] := by
  rw [show 24=(23:ℕ)+1 by decide,branches,layer23]
  decide +kernel

theorem layer25 : branches 17 25 = [35,4623366,4701447,7340049,8822795,11986180,11993100,15421448,15728656,19136526,19152906,19365903,20156425,20774925,26795714,28881669,33554431] := by
  rw [show 25=(24:ℕ)+1 by decide,branches,layer24]
  decide +kernel

theorem layer26 : branches 17 26 = [35,4701447,7340049,8822795,11986180,15728656,19365903,20156425,20774925,38177798,45547532,48975880,52690958,52707338,60350146,62436101,67108863] := by
  rw [show 26=(25:ℕ)+1 by decide,branches,layer25]
  decide +kernel

theorem layer27 : branches 17 27 = [35,4701447,11986180,15728656,20774925,38177798,60350146,74448913,75931659,86474767,87265289,112656396,116084744,119799822,119816202,129544965,134217727] := by
  rw [show 27=(26:ℕ)+1 by decide,branches,layer26]
  decide +kernel

theorem layer28 : branches 17 28 = [35,4701447,11986180,15728656,20774925,38177798,60350146,74448913,86474767,116084744,210149387,221483017,246874124,254017550,254033930,263762693,268435455] := by
  rw [show 28=(27:ℕ)+1 by decide,branches,layer27]
  decide +kernel

theorem layer29 : branches 17 29 = [35,4701447,15728656,60350146,86474767,254017550,263762693,280421636,289210381,306613254,342884369,384520200,478584843,489918473,515309580,522469386,536870911] := by
  rw [show 29=(28:ℕ)+1 by decide,branches,layer28]
  decide +kernel

theorem layer30 : branches 17 30 = [35,60350146,254017550,263762693,280421636,342884369,478584843,489918473,541572359,552599568,623345679,826081293,843484166,921391112,1052180492,1059340298,1073741823] := by
  rw [show 30=(29:ℕ)+1 by decide,branches,layer29]
  decide +kernel

theorem layer31 : branches 17 31 = [35,60350146,254017550,263762693,280421636,478584843,489918473,541572359,552599568,826081293,921391112,1059340298,1416626193,1697087503,1917225990,2125922316,2147483647] := by
  rw [show 31=(30:ℕ)+1 by decide,branches,layer30]
  decide +kernel

theorem layer32 : branches 17 32 = [35,478584843,541572359,1059340298,2207833794,2401501198,2411246341,2427905284,2637402121,2700083216,2973564941,3068874760,3564109841,3844571151,4064709638,4273405964,4294967295] := by
  rw [show 32=(31:ℕ)+1 by decide,branches,layer31]
  decide +kernel

end Window.Delay
