(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 89 89 90 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 155 150 true 84 9674948331779185631559744))) (fork
    (finish (stop 148 145 true 80 1187319958815281625694240))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 940122591280160742309904))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 971988209634134928130096))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 150 true 81 1558759181338052574834696))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 162 160 true 86 39214531273749533854531656))) (fork
    (finish (stop 152 151 true 81 1520076315564031078301736))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 155 155 true 83 5290425724455994586562584))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1550149079804090033111096))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork (fork
    (finish (stop 153 156 true 81 1475444377991584776454212))
    (finish (stop 152 156 true 80 1086762536642031603026244)))
    (finish (stop 79 80 false 80 0)))) (fork
    (finish (stop 153 151 true 81 1681814371755837400023076))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 2680691512568791013785620))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1555836189384736476495924))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 965335637126209713045516))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 153 151 true 81 1813388729421943762059340))) (fork
    (finish (stop 151 148 true 80 946605782804161340899372))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1700750042334578790629404))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1104480354669285693456444))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 157 153 true 84 10383303304209632413614146))) (fork
    (finish (stop 150 148 true 80 1094409242708551187562530))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 154 156 true 82 2839413799386245902630930))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 153 true 82 2727857414975265452326962))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 81 1786039677651494073510922))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 158 160 true 82 3116761878693965841039434))) (fork (fork
    (finish (stop 161 163 true 83 5486977987238388289241130))
    (finish (stop 162 166 true 83 4884205543720840857929386)))
    (finish (stop 82 85 false 80 0)))) (fork (fork (fork
    (finish (stop 154 158 true 81 1479708302346903953080346))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 155 155 true 81 1990221523955532737544250))
    (finish (stop 80 79 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork
    (finish (stop 80 82 false 80 0))
    (finish (stop 154 158 true 81 1215063767641880525673862))))
    (finish (stop 154 154 true 81 1277400133616239030304838))) (fork
    (finish (stop 152 151 true 80 1133424223052119148593190))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 171 171 true 90 619146739781916763520761878))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 3269329638723252773716022))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1114481122221422103953422))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 1174847079545466771210286))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 161 161 true 85 19936295450568067588816926))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1237333805488141884194878))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1344693855997131474600001))) (fork
    (finish (stop 154 151 true 82 3260603177616026298744865))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 150 151 true 80 1078322842755374626373649))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 157 155 true 83 5167006775000742481625137))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 156 true 81 1345241675204139057745929))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1888946593147858085478473))) (fork
    (finish (stop 160 157 true 84 9968442568057479260799017))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 2849208599411123390775321))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 3000902490853014574727225))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 155 155 true 81 1441502368895959201480773))) (fork (fork (fork
    (finish (stop 159 164 true 82 2676739577699973476646949))
    (finish (stop 158 163 true 81 1366883151355611991182117)))
    (finish (stop 83 86 false 80 0)))
    (finish (stop 82 83 false 80 0)))) (fork (fork (fork
    (finish (stop 157 161 true 82 2495861557802023671300117))
    (finish (stop 81 82 false 80 0)))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 154 154 true 80 990082745195386342735925))
    (finish (stop 81 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 163 true 81 1276170997607959757320205))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 160 162 true 82 3097872412762487260184653))) (fork (fork
    (finish (stop 157 163 true 80 1088133525957674459463725))
    (finish (stop 160 164 true 81 1724693336747585671520429)))
    (finish (stop 84 86 false 80 0)))) (fork (fork
    (finish (stop 155 154 true 80 873699106996252160557085))
    (finish (stop 82 82 false 80 0))) (fork
    (finish (stop 155 154 true 80 1191281508908125988585533))
    (finish (stop 82 82 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 152 151 true 80 1148715646958041198231619))) (fork (fork (fork (fork
    (finish (stop 154 159 true 80 933831781804424082489379))
    (finish (stop 159 165 true 82 2643920415759012779080227)))
    (finish (stop 83 89 false 80 0)))
    (finish (stop 82 83 false 80 0)))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1949179126128976049733651))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 1080185037961089211433011))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1312929766093964055592971))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 906694364710971881029707))) (fork
    (finish (stop 157 156 true 82 2828082635663531009114155))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 151 true 81 1480218398320890885439515))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1744194992401459233947707))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 156 157 true 82 2921274959348661355526151))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 1171146887751672012996679))) (fork
    (finish (stop 153 152 true 80 961588214228376593891367))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 1095570195080895336022039))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1235818866631088487268407))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1514332384079008176275471))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 153 151 true 80 1119460700627806311153711))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1070272127387173694472223))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 1021802047730919483113535))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760214 0 data=true.
Proof. vm_compute;reflexivity. Qed.
