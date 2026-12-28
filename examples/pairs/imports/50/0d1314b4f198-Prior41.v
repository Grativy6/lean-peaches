(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 85 85 87 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1448585918620263669301312))) (fork
    (finish (stop 154 150 true 83 5457525056954097387700256))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 82 3154437359025814120693776))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1104585117403817585934384))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 163 162 true 87 77500097187568411234912264))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 154 153 true 82 3211209208351358745313352))) (fork
    (finish (stop 154 152 true 82 3023573334282675265994792))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 155 155 true 83 5124737714446369860616216))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1243943504474052937908280))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 159 161 true 84 9943782315367928794514308))))
    (finish (stop 151 150 true 80 1154618605061628254748740))) (fork
    (finish (stop 151 149 true 80 1066513490420722755960868))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 84 10160803432390295151443988))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1328336998323303946911796))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 1170548932035097791496204))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 159 156 true 84 10258175385049512867266604))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1837562557296402143117340))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 157 155 true 83 5195857509753621984575548))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 153 151 true 81 1937350849597271948918850))) (fork
    (finish (stop 155 155 true 81 1319766665071026155552802)) (fork (fork (fork
    (finish (stop 83 87 false 80 0))
    (finish (stop 156 162 true 81 1795809924083040406833762)))
    (finish (stop 82 86 false 80 0)))
    (finish (stop 81 81 false 80 0))))) (fork (fork (fork
    (finish (stop 151 153 true 80 1119750891277027704307730))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 160 158 true 84 10348473275339481924239410))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 160 true 84 9985180247431014509953034))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 906694364710971881029706))) (fork
    (finish (stop 154 154 true 81 1844308308209133842071594))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1130880359519106250047514))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1256020357234809659981882))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 155 156 true 82 2828301506552175630449158))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1369486280032197111971910))) (fork
    (finish (stop 154 153 true 81 1260788874130560412287014))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 890386627895927406329878))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 982692932682022171705398))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 2005068656235844978606094))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 156 153 true 82 2659547678266638410448942))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1554117193802887737638942))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 2481308438842819206971454))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0))
    (finish (stop 153 153 true 81 1311637290617043958104129))) (fork
    (finish (stop 154 153 true 81 1344515848177586836340769))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 159 162 true 83 4840162061360145287872529))
    (finish (stop 81 86 false 80 0)))
    (finish (stop 154 156 true 80 81))) (fork (fork
    (finish (stop 157 161 true 81 1645621909495932684075057))
    (finish (stop 158 161 true 81 1724693336747585671520433)))
    (finish (stop 82 85 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 82 2873591271651788217720841))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 156 true 81 1360041547066457821544521))) (fork
    (finish (stop 153 154 true 80 904883457941763228958761))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 150 true 80 921885089560092133556249))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1793420128962153172435001))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 156 true 81 1981122226939621620857093))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 154 true 80 873637799330884364533829))) (fork
    (finish (stop 153 153 true 80 1178517550609775907045413))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 156 true 81 1708890473508981157396501))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1378844111539526661308469))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1313638512532948534296589))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork
    (finish (stop 161 160 true 84 9884444265110714384908333))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1253724163531772948119581))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 157 true 82 2562326538814551557668925))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0)) (fork
    (finish (stop 155 158 true 81 1307505219944533018542147))
    (finish (stop 156 158 true 81 1651860151398948715164099)))) (fork
    (finish (stop 153 152 true 80 1093657431665653309243427))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 2587244227407079224115219))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 3186062801385581786955827))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1511114282820704612876299))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 156 true 81 1813388729421943762059339))) (fork
    (finish (stop 155 155 true 81 1334462834224425011773483))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1044079129159362272034843))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 1160853604558542083194939))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 158 158 true 83 5387098187066790357099527))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 155 true 81 1303373149272022078980167))) (fork
    (finish (stop 155 154 true 81 1697382584125737605791783))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 1099620137974726565822487))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1848089937328352945766455))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 160 161 true 84 9711326690107607329800207))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 153 151 true 80 994839172402237791010863))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1933254754767513273237535))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1328755869117446422003775))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760216 0 data=true.
Proof. vm_compute;reflexivity. Qed.
