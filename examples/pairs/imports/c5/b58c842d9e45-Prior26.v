(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 92 92 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 151 146 true 82 2690568303614980360503360))) (fork
    (finish (stop 148 145 true 80 1136345683953508084088864))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 82 2951187837159264154026000))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 881057083400210048090160))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1024025899268506634778632))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 1171146887751672012996680))) (fork
    (finish (stop 156 154 true 83 5120947285697132652134440))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 155 155 true 83 5659195636063868425338904))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 162 159 true 86 38992499344549338050199608))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 84 92 false 80 0))
    (finish (stop 153 166 true 81 1823170147222277520121988)))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 82 86 false 80 0)))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 80 83 false 80 0)))
    (finish (stop 79 80 false 80 0))))
    (finish (stop 161 159 true 85 19756020181085160751497284))) (fork
    (finish (stop 151 149 true 80 922761445012280090558500))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1763655178599525680939028))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 882714029760713691496500))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1811495444906503307526156))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 155 151 true 82 2422727892585495337631788))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 2964795607541393064460316))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1045782815026741900214332))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 151 150 true 80 940931521711776808828994))) (fork
    (finish (stop 155 155 true 81 1510336856113241934266402)) (fork (fork
    (finish (stop 82 86 false 80 0))
    (finish (stop 154 159 true 80 1170726529272533603257698)))
    (finish (stop 81 81 false 80 0))))) (fork (fork (fork
    (finish (stop 153 154 true 81 1271647647564025938575378))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1748039084899397594513458))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 157 true 82 2489860671978145241825290))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 154 154 true 81 1879613988835316228685866))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 163 164 true 86 39515550488627816339341338))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 157 true 83 5211334328031464298381370))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1534147877869413090941446))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 953918029539668333166662))) (fork
    (finish (stop 158 157 true 83 4839911893713271264378918))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1878980971713628253192214))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1026334758626281301999670))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1428518551658836414955534))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 158 157 true 83 5143683880027687464468526))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 156 152 true 82 3067060060676560414310430))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 157 true 83 4941071080607545657655358))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 160 154 true 86 39525026869998213027332161))) (fork
    (finish (stop 149 146 true 80 1091535240408807604486177))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 149 150 true 80 953781934761374369447953))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 148 true 81 1982983572821603499638833))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 150 true 80 1001577093665304809756681))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 153 153 true 81 1624494070107157953511497))) (fork
    (finish (stop 151 148 true 80 1038224446729928784740393))
    (finish (stop 78 76 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 905315545134751809536025))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 153 152 true 81 1765337266952939593793593))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 79 false 80 0)) (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 154 157 true 81 1516270675091050765345669))))
    (finish (stop 152 151 true 80 937389746849624574918725))) (fork
    (finish (stop 156 153 true 82 3270344574835800313692197))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 1772428314439670833348629))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 150 true 80 1005473941037113088671797))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 82 2721441680035190011592717))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 1505485599899462930530349))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 159 true 83 5116727335962540788154397))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 1079577250169777798774845))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 156 155 true 82 2733069601960807167426627))) (fork
    (finish (stop 155 155 true 81 1517423384147777038581795))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 162 true 80 889149574925681007525907)) (fork (fork (fork (fork (fork (fork
    (finish (stop 90 100 false 80 0))
    (finish (stop 159 177 true 81 1724693336747585671520403)))
    (finish (stop 89 99 false 80 0)))
    (finish (stop 88 97 false 80 0)))
    (finish (stop 87 96 false 80 0)))
    (finish (stop 86 93 false 80 0)))
    (finish (stop 85 92 false 80 0))))
    (finish (stop 156 159 true 80 83))) (fork
    (finish (stop 155 157 true 80 1097241025433870480179251))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 81 1599325155699543949344779))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 154 153 true 80 75))) (fork
    (finish (stop 156 156 true 81 1501517734269278104846379))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 157 160 true 82 3020579848280907232313371))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 154 151 true 80 1099287596212536454676539))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 81 84 false 80 0)) (fork
    (finish (stop 83 87 false 80 0))
    (finish (stop 157 162 true 81 1606712229372039650591623))))
    (finish (stop 167 170 true 86 38772990007601222027051079))) (fork
    (finish (stop 155 156 true 80 1113389947643498661412903))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 158 160 true 82 2904056242700390609453079))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 157 157 true 81 1361869359996823901569079))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 80 988046277151579809644559))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 156 157 true 80 79))) (fork
    (finish (stop 156 156 true 80 909923566678036512243759))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork
    (finish (stop 160 165 true 82 2499124821387617696219167))
    (finish (stop 84 86 false 80 0)))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 160 163 true 81 1245662510437421746749503)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760201 0 data=true.
Proof. vm_compute;reflexivity. Qed.
