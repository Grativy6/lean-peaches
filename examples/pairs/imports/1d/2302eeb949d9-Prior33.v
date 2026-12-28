(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 88 88 89 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 153 149 true 83 5084808110429890483847232))) (fork
    (finish (stop 150 146 true 81 1856166683063573293301792))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 1200616548229545896968208))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1076311356813599026708528))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 157 true 84 9804746873268237729533960))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 162 160 true 86 39365647001201362501369928))) (fork
    (finish (stop 152 151 true 81 1485609468437937046683688))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1949774623304320989265944))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 152 true 82 2645286158600041838673976))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 82 2504215013151302840909060))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 150 true 80 873637799330884364533828))) (fork
    (finish (stop 151 149 true 80 1187786360294502014386212))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1191977545982720635568148))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1654585609607772811296820))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 83 5256057644215677432561676))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 159 156 true 84 9924818429472991046795308))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 83 5532897527716342503833628))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 159 156 true 84 10220307873574334815535164))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 79 false 80 0)) (fork (fork
    (finish (stop 160 163 true 84 10070151376814339065380930))
    (finish (stop 159 162 true 83 5539595214047648021587266)))
    (finish (stop 80 82 false 80 0)))) (fork
    (finish (stop 152 151 true 80 1182351774547202036203554))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1519232347383202584723474))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 155 true 82 2512486102458367752536114))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1463401133344529504518154))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 906694364710971881029706))) (fork
    (finish (stop 156 155 true 82 3041979493306325652209706))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 2011767309038997311848474))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 170 169 true 89 309922990865887154608799802))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 155 156 true 82 2533102493584101807514630))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 925583830642450461884486))) (fork
    (finish (stop 154 153 true 81 1500641510187437366706214))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1234088226108597965160470))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 980440988753148847849526))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 82 3206115624148445610901518))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 156 153 true 82 2813425125599961329696814))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1318958103522229908144158))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 2010252382176572096905278))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0))
    (finish (stop 154 154 true 81 1493448400207525298831425))) (fork (fork
    (finish (stop 154 157 true 80 1156824766784617001779233))
    (finish (stop 157 160 true 81 1724693336747585671520417)))
    (finish (stop 81 84 false 80 0)))) (fork (fork (fork
    (finish (stop 158 160 true 83 5606317290371504639311889))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1296109275418637696499761))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 82 2763676687064860625625097))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 156 true 81 1662273001970115115221065))) (fork
    (finish (stop 153 154 true 80 1074129193135095809048617))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 150 true 80 1118647529631526443548697))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5277050853794054576013369))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 156 157 true 82 2854739088458345667084805))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 157 158 true 82 2880643554550483580354629))) (fork
    (finish (stop 161 160 true 84 10506044952892563567673381))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 156 true 81 1460208730826868181172245))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 153 true 80 1045822590818650836434997))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 862371264976952758763533))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork
    (finish (stop 155 153 true 81 1282818203784645894471725))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 151 true 80 878910079121928090550301))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 151 true 80 1006306782709003459756093))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 79 81 false 80 0)) (fork (fork
    (finish (stop 82 84 false 80 0))
    (finish (stop 157 163 true 82 3229700951108984898141827)))
    (finish (stop 81 83 false 80 0))))
    (finish (stop 155 156 true 81 1329346164927805127655491))) (fork
    (finish (stop 155 155 true 81 1576156851478724406673443))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 83 5081184801525443671883795))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 1090224624380010106454067))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1107466765685815497949195))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 156 true 81 1813388729421943762059339))) (fork
    (finish (stop 155 155 true 81 1501490876912162792538155))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 162 162 true 85 19539711119262864130441243))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1978634662834233925435451))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1656451750586524551874567))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 155 true 81 1548936206381243630092359))) (fork
    (finish (stop 153 152 true 80 923901076386689985806375))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 926657600443021856342039))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1420041888009207351869495))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 156 true 82 3191911048565698499969039))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 155 153 true 81 1669399952884028552511535))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 157 153 true 82 2421407542594688228786207))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 4960255694444203591335999))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760208 0 data=true.
Proof. vm_compute;reflexivity. Qed.
