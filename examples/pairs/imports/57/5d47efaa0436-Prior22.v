(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 93 93 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 151 146 true 82 2662234104717762489221184))) (fork
    (finish (stop 152 149 true 82 3207320601567992356012064))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1643417605671025043832848))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1449155299713952866369584))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 82 3273520470009874922651656))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 152 151 true 81 1398759647281176595398696))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 931447821441378352627736))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 152 true 82 2941965143537512557314104))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 153 154 true 81 1344103560186772768948292))
    (finish (stop 154 155 true 81 1499727184148179896394948)))) (fork
    (finish (stop 153 151 true 81 1452524048993665490616356))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1188564145460175643344916))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1066814481171374040678452))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1219692799294622112284684))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1478664640313389077233708))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 2506646663522008468291612))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 150 true 82 2736057974500748114788412))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 75 false 80 0))
    (finish (stop 156 154 true 83 5689271020237205071200322))) (fork
    (finish (stop 153 150 true 81 1486350379278249165324322))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 162 166 true 85 19866008701103914119856146))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 154 156 true 80 1071339225198995041157170)) (fork
    (finish (stop 82 86 false 80 0))
    (finish (stop 161 162 true 83 5133202002661597510900466)))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1479231787757676736249866))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 154 154 true 81 1359244689296327629078570))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 1279034629528350361649178))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1868682844782888143028282))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 151 153 true 80 988728921197162975784966))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 70))) (fork
    (finish (stop 154 153 true 81 1325480336175701170323494))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 83 5281030375522869065023510))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1703581026558673835524150))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1334816040788512258129934))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1345340226126450570297390))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 156 152 true 82 2711138279689709997260830))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 2916946746887543977934910))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 150 146 true 81 1566645080692004799643713))) (fork
    (finish (stop 149 146 true 80 1146927717344399547432993))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 3015151494217008085467153))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 156 152 true 83 5509363366036431125348401))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 150 true 80 1065637550792893102014473))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 153 152 true 81 1750342419755462563987497))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 3137665080375008234045465))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 153 152 true 81 1251191921973516184846393))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork (fork
    (finish (stop 158 161 true 83 4964682913021893883723845))
    (finish (stop 157 161 true 82 2836602286805672965322565)))
    (finish (stop 80 81 false 80 0)))) (fork
    (finish (stop 160 157 true 84 10277561945615648128237605))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 156 true 82 3255150072279015675133973))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 164 160 true 86 39323289745986017512390709))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1332217017926048208519181))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 162 159 true 85 19511983338157609672769581))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 156 151 true 82 2465694621977843236601885))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 156 true 83 5426404917186843960672317))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 153 151 true 81 1632758211452179832635459))) (fork
    (finish (stop 154 151 true 81 1436342763241740007637027))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1974191744160583366213651))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5045603825313667579117619))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 166 true 81 1851972453034040182447115)) (fork (fork (fork (fork (fork (fork
    (finish (stop 91 104 false 80 0))
    (finish (stop 160 178 true 81 1724693336747585671520395)))
    (finish (stop 90 99 false 80 0)))
    (finish (stop 89 98 false 80 0)))
    (finish (stop 88 96 false 80 0)))
    (finish (stop 87 95 false 80 0)))
    (finish (stop 86 92 false 80 0))))
    (finish (stop 157 161 true 80 75))) (fork
    (finish (stop 158 159 true 81 1219301618024014577401899))
    (finish (stop 83 86 false 80 0)))) (fork (fork (fork
    (finish (stop 154 153 true 80 1049313843291132738404379))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 155 157 true 80 1181663837716695671111739))
    (finish (stop 82 81 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 157 true 80 1103595734507644326280199))
    (finish (stop 82 84 false 80 0)))
    (finish (stop 155 157 true 80 71))) (fork
    (finish (stop 157 157 true 81 1504082445104264775729191))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 156 159 true 81 1956378430667011213230103))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 155 156 true 80 935672758498888828059703))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 164 true 82 2937206394555721033842703))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 156 157 true 80 79))) (fork
    (finish (stop 158 157 true 81 1333361824868297934372911))
    (finish (stop 83 85 false 80 0)))) (fork (fork
    (finish (stop 157 157 true 80 1035208282482653043621919))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 158 158 true 80 955458332669823080726591)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760197 0 data=true.
Proof. vm_compute;reflexivity. Qed.
