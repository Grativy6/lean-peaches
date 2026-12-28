(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 88 88 88 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1434418819171654733660224))) (fork
    (finish (stop 148 145 true 80 1045895947744337092149280))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 875138308629584603512848))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 153 150 true 82 3053366958539285054095408))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 884941926120513367457800))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 150 147 true 80 1194072131977235050528808))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 982572664958464364118040))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 979701966068695858937912))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 81 1330570678022867766117380))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 150 true 80 68))) (fork
    (finish (stop 153 151 true 81 1316359196479308355862564))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1603776797236856356864020))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1447029186358668274171956))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 1165244436884736732037132))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 155 151 true 82 3215018059056313024905260))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 2005038993909379432972316))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1141558310257441892204604))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 167 169 true 88 154742504910672534362390786))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 906694364710971881029698))) (fork
    (finish (stop 158 157 true 83 5393228218984886219833378))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 1116854358764741715820562))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1797895121724690611044402))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 157 true 82 3261763499361055653036042))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 154 154 true 81 1789708053576316667035690))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 1267759251893693943119898))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 157 true 83 5511868682480340313309242))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 159 160 true 84 10050352871440349248163846))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 70))) (fork
    (finish (stop 156 154 true 82 2654534885111150338375718))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1261623657588013102268438))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1471006783120353022443574))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1351828639742303967117326))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1936896648064052752285742))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 877876672393363213778974))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1274743802469624854872126))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 79 81 false 80 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 86 94 false 80 0))
    (finish (stop 155 170 true 81 1724693336747585671520385)))
    (finish (stop 85 93 false 80 0)))
    (finish (stop 84 90 false 80 0)))
    (finish (stop 83 89 false 80 0)))
    (finish (stop 82 87 false 80 0)))
    (finish (stop 81 86 false 80 0))))
    (finish (stop 161 164 true 84 9822522284368862044487745))) (fork
    (finish (stop 155 155 true 81 1822973319474538031874081))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 1063104725401156074864657))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1801967276507759013527601))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 157 true 81 1257158382484172897550345))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 155 true 80 73))) (fork
    (finish (stop 159 158 true 83 4985520921427061837398057))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 157 true 81 2060040026129416704753689))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1314874694201979984412729))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 156 true 81 1349530092532249341036549))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 154 true 80 69))) (fork
    (finish (stop 153 153 true 80 954454489205732242620453))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 1102594847548099038019605))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1770347287351208647327797))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1714632392899468286492685))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork
    (finish (stop 155 153 true 81 1748323124676096038010925))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 162 163 true 85 19463428847556388882219037))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 161 160 true 84 10237942960908801146880061))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1281062826255949198606851))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 156 true 81 1813388729421943762059331))) (fork (fork
    (finish (stop 162 160 true 85 19727165991902042264698915))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 2565839609652607327404051))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 1031072545434275063791667))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1995767718124970367385611))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 155 155 true 81 1243794180310058074636331))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 994110128774104613912603))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1522336001426954456662075))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 80 892203392579127958970375))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 155 154 true 81 1677545696389249837826087))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1982263640197027820732439))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 865279118422484723957815))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 156 true 82 2687761441030628947525647))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 157 154 true 82 2808492384719498140188719))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1179734610499698564268063))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1926135229200456541536319))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760192 0 data=true.
Proof. vm_compute;reflexivity. Qed.
