(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 96 96 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1888946593147858085478464))) (fork
    (finish (stop 148 145 true 80 992671183776211370246176))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 156 156 true 84 10302494843962121897639952))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1938644684230619591344176))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1203763170558031576141832))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 156 154 true 83 4991523154576258277310504))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1658208241795162320142360))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 944768444479108395565112))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork (fork (fork (fork
    (finish (stop 151 158 true 80 1185313987200280948637764))
    (finish (stop 154 161 true 81 1517862014835587080744004)))
    (finish (stop 81 86 false 80 0)))
    (finish (stop 80 84 false 80 0)))
    (finish (stop 79 80 false 80 0)))) (fork
    (finish (stop 155 152 true 82 2673126586977349500141604))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 2024556077693468051243028))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 157 155 true 83 4965478086586500927979572))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 2010892698546660719230988))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 155 151 true 82 3189621371437381880643628))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1331012686653252203184156))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1726024949488855325605948))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1284483683340543498125378))) (fork
    (finish (stop 150 148 true 80 1030975856713380288004130))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 81 1706720600225598655168530))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 153 true 82 3154496850920960239337522))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 154 true 80 1030730793824529343207434))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 153 152 true 80 74))) (fork
    (finish (stop 157 156 true 82 2862039212997953546354730))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 160 164 true 83 5447217602707058841354266))
    (finish (stop 82 85 false 80 0))) (fork
    (finish (stop 83 85 false 80 0))
    (finish (stop 164 168 true 84 10157514802953232716980442)))) (fork
    (finish (stop 156 157 true 81 1431098405238387014369338))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork (fork
    (finish (stop 81 83 false 80 0))
    (finish (stop 152 158 true 80 1110252193594111720201862)))
    (finish (stop 80 82 false 80 0))))
    (finish (stop 154 154 true 81 1964504456873772408897606))) (fork
    (finish (stop 156 154 true 82 2838804134852576917061670))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1879705190789006185463830))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1737450149397930046390326))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 156 true 83 5510638236834761745039374))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 1066835015052400059744302))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 161 161 true 85 19885648752570271558271006))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 160 158 true 84 9789465718988774527991870))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 150 146 true 81 1888946593147858085478465))) (fork
    (finish (stop 149 146 true 80 1025530239711054368079905))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 151 151 true 81 1844216205628035803643921))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 147 true 80 1035058776040052864581681))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 155 true 82 2824222252185300154863625))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 153 152 true 81 1319936800999331577462825))
    (finish (stop 78 76 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 1080540635560272539418649))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 153 152 true 81 1866810500259406623539257))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork
    (finish (stop 158 159 true 83 4949040074047388183953477))
    (finish (stop 153 155 true 80 981562461488479168380101)))) (fork
    (finish (stop 154 152 true 81 1227946996243835280949285))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 868951580776056290803733))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 153 true 82 2603463768890841879281717))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 159 true 83 4989845261804176269869069))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 1479083260454064791486509))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 148 true 80 1008951073490230132604957))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 899610814986667413209149))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 152 149 true 81 1888946593147858085478467))) (fork
    (finish (stop 153 150 true 81 2023328662739770203439139))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 159 160 true 84 9906513252728310007332883))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2919267114005555941736499))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1134691879008537590222859))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 155 155 true 81 2003820014273168291135531))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1186880513489783662575643))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 2499607608963939082174523))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 154 154 true 80 982252228436886204448839))) (fork
    (finish (stop 157 157 true 81 1428076620397015654727719))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 159 166 true 81 1434225848147771619278871))
    (finish (stop 85 88 false 80 0))) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 171 177 true 86 38701651373436481176546007)))) (fork
    (finish (stop 165 166 true 84 10404075979598693545279543))
    (finish (stop 84 85 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 160 167 true 81 1249817481655861213848591))
    (finish (stop 86 91 false 80 0)))
    (finish (stop 159 165 true 80 79))) (fork
    (finish (stop 164 168 true 82 2846056048709406294016047)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 94 104 false 80 0))
    (finish (stop 163 182 true 81 1724693336747585671520367)))
    (finish (stop 93 103 false 80 0)))
    (finish (stop 92 101 false 80 0)))
    (finish (stop 91 100 false 80 0)))
    (finish (stop 90 97 false 80 0)))
    (finish (stop 89 96 false 80 0)))
    (finish (stop 88 94 false 80 0))))) (fork (fork (fork
    (finish (stop 158 160 true 80 1104480672981526484353055))
    (finish (stop 86 89 false 80 0)))
    (finish (stop 86 88 false 80 0))) (fork
    (finish (stop 166 169 true 83 5085951808562460476047423)) (fork
    (finish (stop 88 93 false 80 0))
    (finish (stop 161 168 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760183 0 data=true.
Proof. vm_compute;reflexivity. Qed.
