(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 88 88 88 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 151 146 true 82 2440282880022889164177472))) (fork
    (finish (stop 158 153 true 85 20113146643430230393356320))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 956256560386247389872144))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1131377337831819327832112))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1165915459442325801111560))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 156 155 true 83 4911261142184431022243912))) (fork
    (finish (stop 152 151 true 81 1755522636707596366512168))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1750852144963355221688344))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1326159489889071802613816))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 150 152 true 80 1098826841589828909488388))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 163 160 true 86 38784795923808396140085316))) (fork
    (finish (stop 151 149 true 80 992850516716312126816292))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1709745441022949451628564))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 157 155 true 83 5312970411500457045262388))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 1189269958294843814510604))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1680425082838555209760812))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 1180963137988843123245084))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1340783146253505049657404))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 79 false 80 0)) (fork
    (finish (stop 152 154 true 80 1054858613111006999609410))
    (finish (stop 157 158 true 82 2924343375920156784961986)))) (fork
    (finish (stop 154 154 true 81 1746409395451387971633186))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 159 160 true 84 10399319785956486051528722))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 168 166 true 88 155030323621789507424092210))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 158 true 83 5467133538240624228253706))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 155 true 81 1511157274518286468382794))) (fork
    (finish (stop 152 150 true 80 866345430498970167148586))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 1281898209073548337610778))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 1123277586880395726553146))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 151 153 true 80 1182999008105572247829510))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 166 167 true 87 78107941626663931834531910))) (fork
    (finish (stop 158 157 true 83 4930170998453493592752166))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 156 true 82 3190271061478046437474326))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 3265750465969794855206966))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 82 3022439477645144533237774))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1791832238546535814529070))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1180027839827937228488734))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1862088133776536978325566))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 162 159 true 87 77507020491718769481089089))) (fork
    (finish (stop 151 147 true 81 1435449400024872299528225))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 149 150 true 80 946313498214144335151121))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 147 true 80 998436769381771282219057))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 156 true 83 5415369949196384584912905))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 153 153 true 81 1586715138244200791801929))) (fork
    (finish (stop 153 152 true 81 1852058538698942521016361))
    (finish (stop 78 76 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 1018098677644898508734489))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 147 true 80 998674442348506132774969))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 155 true 81 1735571424038261722521349))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 958640396022537978380357))) (fork
    (finish (stop 160 157 true 84 10002305604055339685117989))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 2044440663042541727252501))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 152 true 81 1635581427986585849167925))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1342939522362469746540557))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 1428005611674535901265965))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 150 true 81 1388496304794847972163613))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 150 true 81 1472271538010906733576253))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 153 153 true 80 870096024468732130623555))) (fork (fork
    (finish (stop 165 171 true 85 20185492166131791029076003))
    (finish (stop 158 160 true 81 1724693336747585671520419)))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 157 160 true 82 2594236254268612105207827))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 154 153 true 80 935236053450221965803571))
    (finish (stop 81 80 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 155 true 80 1166528513779531372961803))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 156 157 true 81 1360041547066457821544523))) (fork
    (finish (stop 156 156 true 81 1491576152441067023630379))
    (finish (stop 81 81 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 80 909080670016722238963739))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 156 156 true 81 1644315096614358866722875))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 157 true 80 1204248468358842155294983))
    (finish (stop 82 84 false 80 0)))
    (finish (stop 157 158 true 81 1761442698110377664708679))) (fork
    (finish (stop 161 161 true 83 5046235823988183782129703))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 154 157 true 80 910830672527224146493463))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 161 161 true 83 5129247181594585248825399))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 80 1005803843011432166817807))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 158 158 true 81 1813388729421943762059343))) (fork
    (finish (stop 158 157 true 81 1898146080062614125150255))
    (finish (stop 83 85 false 80 0)))) (fork (fork
    (finish (stop 157 157 true 80 1141192027394058232004639))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 158 158 true 80 909083218068517267963967)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760209 0 data=true.
Proof. vm_compute;reflexivity. Qed.
