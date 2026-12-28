(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 93 93 88 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 151 146 true 82 2747236701409416103067712))) (fork
    (finish (stop 150 146 true 81 1676916227218474025353248))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 1149737490407854402699280))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 153 150 true 82 2616116253741570588672048))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 150 true 81 1408624827729093402101768))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 152 152 true 81 1246704751477586336415816))) (fork
    (finish (stop 154 152 true 82 2865184673318308711235624))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 155 155 true 83 4867300439354642605801496))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1404643468393678303658040))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork (fork
    (finish (stop 153 156 true 81 1621247443150185072427076))
    (finish (stop 156 160 true 82 2533243429110423963983684)))
    (finish (stop 79 80 false 80 0)))) (fork
    (finish (stop 161 158 true 85 19674319859285977982828580))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1009044700198882963882004))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1990764622041796600397876))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 82 3037475634252546854633484))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 155 152 true 82 2720083094132915643088972))) (fork
    (finish (stop 153 150 true 81 1438298555268106429661228))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1674809376039244176293916))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1231892015986397566468156))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 75 false 80 0))
    (finish (stop 152 150 true 81 1930267299872967481098306))) (fork (fork
    (finish (stop 162 165 true 86 39198192355276141684064290))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 155 159 true 81 1764801564795396221304850))
    (finish (stop 81 81 false 80 0))) (fork (fork (fork
    (finish (stop 154 163 true 80 82))
    (finish (stop 159 166 true 82 2957308481842492664970834)))
    (finish (stop 83 90 false 80 0)))
    (finish (stop 82 88 false 80 0)))) (fork
    (finish (stop 155 155 true 81 1697360519645360885334066))
    (finish (stop 80 79 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 158 true 83 5331076799950239150305290))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 155 true 81 1737830865696029438640202))) (fork
    (finish (stop 156 155 true 82 2904282471366700207964202))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 1621170009724153522815002))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 155 true 82 2815853977677597207691322))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 155 156 true 82 2458222707497607823815174))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 916139097676711171457094))) (fork
    (finish (stop 152 151 true 80 1030841121541876678131750))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 83 5232485702231732162396182))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 162 160 true 85 19539911386114882623504438))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1221586111024908785942542))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1935261400046553779929134))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 156 152 true 82 3228729948947757475561502))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1392802964541365985214526))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 148 144 true 80 1047184767576343826137153))) (fork
    (finish (stop 149 146 true 80 1130470836894383585886241))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 151 151 true 81 1352877652732878952333329))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 151 true 82 2857999041292899008380977))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 155 true 82 3047189262129787142875145))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 155 154 true 82 2606746298544044157960265))) (fork
    (finish (stop 159 156 true 84 10411362062091623189184553))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 162 162 true 86 39312531434804464437952537))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 155 153 true 82 2421142077203406290681913))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork
    (finish (stop 154 155 true 81 1542442952467297867923525))
    (finish (stop 155 156 true 81 1365388787514688013148357)))) (fork
    (finish (stop 158 156 true 83 5371388783574454198337573))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 1200633886410875357626389))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 150 true 80 1165216187474380354224181))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1718732546830821989859341))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 906694364710971881029709))) (fork
    (finish (stop 156 152 true 82 2724418197913415047970861))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 159 160 true 84 9788717652882802977275933))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 1032408925573302475292733))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 151 150 true 80 1132187364267997439983683))) (fork
    (finish (stop 152 150 true 80 1166443117004673100283939))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1610064127682380335939603))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5632386863991821262913587))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 160 true 81 1798930014671239098002443))
    (finish (stop 82 84 false 80 0)))
    (finish (stop 161 162 true 83 5572392449786181352161355))) (fork
    (finish (stop 157 158 true 81 2051712054918474798989355))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 159 166 true 81 1797452358618091540709403)) (fork (fork (fork (fork (fork (fork
    (finish (stop 91 104 false 80 0))
    (finish (stop 160 178 true 81 1724693336747585671520411)))
    (finish (stop 90 97 false 80 0)))
    (finish (stop 89 96 false 80 0)))
    (finish (stop 88 94 false 80 0)))
    (finish (stop 87 93 false 80 0)))
    (finish (stop 86 90 false 80 0))))
    (finish (stop 84 86 false 80 0))) (fork
    (finish (stop 160 161 true 82 3043029666170596459806779))
    (finish (stop 83 85 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 81 84 false 80 0)) (fork (fork
    (finish (stop 84 88 false 80 0))
    (finish (stop 159 167 true 82 3140080215760223673893511)))
    (finish (stop 83 87 false 80 0))))
    (finish (stop 171 173 true 88 155070709381231974704742471))) (fork
    (finish (stop 155 156 true 80 1175418610737442619129895))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 162 164 true 84 10283729824841951606734871))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 155 156 true 80 1037813389241335146348599))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 80 1129340264583015223394319))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 156 157 true 80 79))) (fork
    (finish (stop 162 162 true 83 5072331686488244429520943))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork
    (finish (stop 158 158 true 81 1762690147232104012840991))
    (finish (stop 84 86 false 80 0)))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 160 163 true 81 1798695897767234104197183)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760205 0 data=true.
Proof. vm_compute;reflexivity. Qed.
