(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 98 98 85 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 147 143 true 80 914958506055993760153664))) (fork
    (finish (stop 150 146 true 81 1867313834646465310359584))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 82 2477878627772809462415376))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1608639471878173293019184))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1071579213103823285590024))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 152 152 true 81 1926725525010815247188040))) (fork
    (finish (stop 150 147 true 80 896619514280135930937384))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1576466633151579934425112))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 152 true 82 2687766704358785722351672))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 151 154 true 80 1178714287015304506450308))))
    (finish (stop 153 152 true 81 1230176468787542578167876))) (fork
    (finish (stop 153 151 true 81 1307032147481151674515492))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 83 5366812523573005839761428))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 906765989959445581398068))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 83 5214806545853722291601420))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 157 155 true 83 5535672504472703250464812))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1354562725071719076200476))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1827186893989078506668092))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 149 146 true 80 1169966296130954601693250))) (fork
    (finish (stop 158 155 true 84 10312289109893989969952802))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 81 2047418696763286772252690))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 153 true 82 2418402573578873836929074))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 161 true 81 2046132569988442205741322))
    (finish (stop 82 87 false 80 0))) (fork
    (finish (stop 155 160 true 80 880721349055188832354378))
    (finish (stop 158 163 true 81 1415578195430596762318794)))) (fork
    (finish (stop 154 156 true 80 979780901367450269909034))
    (finish (stop 81 81 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1193547722704731485765658))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 157 156 true 82 2501587175187349038432314))
    (finish (stop 80 79 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 155 156 true 82 3093106773165089749280006))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1780332164041856245563462))) (fork
    (finish (stop 160 158 true 84 10185495926566528265224230))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 896648225061328717348886))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2607671806281867304370230))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1349479607078670504034318))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1705898752315504346529838))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1068313845713023358992414))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 1070058730227743670140990))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 150 146 true 81 1708316075178094156054593))) (fork
    (finish (stop 151 147 true 81 1433079188386148308221985))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 2474792460128374432464913))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 156 152 true 83 5226362605800819020267569))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 150 true 80 1005365070934643805435913))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 155 154 true 82 2682304162269958481379401))) (fork
    (finish (stop 151 148 true 80 967442560970167022518313))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 2861035539004792332353561))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 147 true 80 1138101851586630564970553))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 79 false 80 0)) (fork (fork (fork (fork
    (finish (stop 83 87 false 80 0))
    (finish (stop 154 163 true 81 1759449894060562694142085)))
    (finish (stop 82 85 false 80 0)))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 80 81 false 80 0))))
    (finish (stop 154 153 true 81 1282122500099108675518533))) (fork
    (finish (stop 158 156 true 83 5505366022841453741342757))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 1909648535713538065301525))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 150 true 80 988395426558995712704565))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1109419190024053006270477))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 1357179436319769926565933))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 150 true 81 1239052578594103484219421))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 150 true 81 2059320721412639504203837))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 152 149 true 81 1330526756548522538958915))) (fork
    (finish (stop 151 149 true 80 1051497271513534708056099))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 2012561789440821842411539))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1345905522455277742325811))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1322462260055291351816203))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 1020031160299843366158411))) (fork
    (finish (stop 153 151 true 80 1036829593542189454983211))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 162 162 true 85 19434493915548555180769307))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1508540142702828925747259))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 81 83 false 80 0))
    (finish (stop 157 158 true 81 2001102797116012159303751))) (fork
    (finish (stop 158 158 true 81 1882470251803298395848743))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork (fork
    (finish (stop 166 177 true 82 3265428417817278692491287))
    (finish (stop 165 177 true 81 1624216799241829317000983))) (fork (fork (fork (fork (fork (fork
    (finish (stop 96 112 false 80 0))
    (finish (stop 165 187 true 81 1724693336747585671520407)))
    (finish (stop 95 111 false 80 0)))
    (finish (stop 94 107 false 80 0)))
    (finish (stop 93 106 false 80 0)))
    (finish (stop 92 104 false 80 0)))
    (finish (stop 91 103 false 80 0))))
    (finish (stop 161 168 true 80 87))) (fork
    (finish (stop 161 165 true 81 1871668177393080615305271))
    (finish (stop 86 88 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 160 165 true 82 2658405567954524303228943))
    (finish (stop 84 88 false 80 0)))
    (finish (stop 157 159 true 80 79))) (fork
    (finish (stop 157 158 true 80 930934235211618502836271))
    (finish (stop 84 86 false 80 0)))) (fork (fork (fork
    (finish (stop 159 166 true 81 2034913480680700725166111))
    (finish (stop 85 88 false 80 0)))
    (finish (stop 85 87 false 80 0))) (fork
    (finish (stop 159 164 true 80 1134006674402267044511807)) (fork
    (finish (stop 87 92 false 80 0))
    (finish (stop 160 166 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760203 0 data=true.
Proof. vm_compute;reflexivity. Qed.
