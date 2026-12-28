(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 93 93 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 151 146 true 82 2501673644300194551955520))) (fork
    (finish (stop 150 146 true 81 1590754341400732416081952))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 1128746018130285322829840))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 153 150 true 82 2591075303064668137848880))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 83 5446901599173315718633480))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 1020031160299843366158408))) (fork
    (finish (stop 150 147 true 80 994083911021758085333032))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 2626916331302041365250072))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 156 154 true 83 5155295425378543894265912))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 161 163 true 85 19765517113398963203244932))))
    (finish (stop 157 156 true 83 5621977297856312626905156))) (fork
    (finish (stop 151 149 true 80 1102767861307901759979556))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1007235702357299696762900))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1015661155451819188551732))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 160 161 true 85 19969288410579309224001548))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 984919689104079519219756))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 1120789512155278365163548))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 993394061857406773624892))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 155 152 true 83 4966748948358149353504834))) (fork
    (finish (stop 150 148 true 80 865782205620637789061154))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 154 156 true 82 3126153944339129137365010))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 150 true 81 1333177521245997284458546))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 159 true 82 2419137046159144933407754))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 159 159 true 83 5496834586060267028742218))) (fork
    (finish (stop 155 155 true 81 1544085910005244107948074))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 153 152 true 80 869317885770880222494746))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 159 160 true 82 2519649131708896054870074)) (fork
    (finish (stop 83 85 false 80 0))
    (finish (stop 156 160 true 80 1125475619228413805430778))))))) (fork (fork (fork (fork (fork
    (finish (stop 151 153 true 80 1168535030043874826017542))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 977529861954016559235142))) (fork
    (finish (stop 158 157 true 83 5096173021268679130611750))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1220472530828998987481110))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2772985185602176968294454))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1915519542018116621434894))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 1151220087451822862630958))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 998012004017109815263262))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 2462271398958750949703742))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 155 152 true 83 5316204068090503099318337))) (fork
    (finish (stop 154 151 true 82 2504783050293145633816609))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 150 151 true 80 921586165613827117285393))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 149 true 80 976581169685311709511729))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 156 true 81 1589951634561723699218441))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 944473296573929042739273))) (fork
    (finish (stop 154 153 true 81 1507533589224050596511785))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 2923199443689521312432153))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 2031851213643876768153657))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 156 156 true 81 1469836567793177072762949))) (fork (fork
    (finish (stop 156 159 true 80 928485885741471230853157))
    (finish (stop 161 165 true 82 2813148053435473020409253)))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork
    (finish (stop 157 165 true 80 973304361916890990247957)) (fork (fork (fork (fork (fork (fork
    (finish (stop 91 103 false 80 0))
    (finish (stop 160 178 true 81 1724693336747585671520405)))
    (finish (stop 90 101 false 80 0)))
    (finish (stop 89 100 false 80 0)))
    (finish (stop 88 97 false 80 0)))
    (finish (stop 87 96 false 80 0)))
    (finish (stop 86 94 false 80 0))))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 164 164 true 84 10115786874256041076326453))
    (finish (stop 83 84 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 156 true 80 1059542573516628225556493))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 154 154 true 80 77))) (fork
    (finish (stop 166 165 true 86 39306600456794545491804205))
    (finish (stop 81 82 false 80 0)))) (fork (fork
    (finish (stop 156 153 true 81 1420483221149130113941533))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 154 152 true 80 960669537870646029058109))
    (finish (stop 81 81 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0)) (fork
    (finish (stop 161 162 true 84 10059230904322703010824259))
    (finish (stop 162 162 true 84 10333634974978808992406211)))) (fork
    (finish (stop 159 158 true 83 4911489519446107317338147))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 83 5617116748345443734257683))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 909619686856129641447475))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1087223749582107542683659))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 155 155 true 81 2038478959116444648865835))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 891629524852914371166235))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 871682444459071152062523))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 2068742650365606698257415))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 155 true 81 1870057127216379504623687))) (fork
    (finish (stop 161 159 true 84 9691024624071485836754983))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 993952697103542686580759))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1680647111989034435477559))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1168302366431977838477327))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 155 153 true 81 1413130889201025957232687))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1593734053550338328231967))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1213057890287140114268223))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760202 0 data=true.
Proof. vm_compute;reflexivity. Qed.
