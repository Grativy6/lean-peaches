(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 93 93 87 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 153 149 true 83 4911261142184431022243904))) (fork
    (finish (stop 152 149 true 82 2657052144687442623987744))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1759383497657750859546640))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 157 153 true 84 10097723616194201749815344))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1126022919164008084994056))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 152 151 true 81 1239028505955330332557352))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 159 158 true 85 19989821606723917329727512))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1862834650450769911742520))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 153 154 true 81 1322262615203500659834948))
    (finish (stop 154 155 true 81 1582902438817871956773060)))) (fork
    (finish (stop 161 158 true 85 19404424062774745843630116))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 3204681939755451195326484))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 152 true 82 3224066967273103001911348))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1502211689556868398596108))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 1183260841940215199170604))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1275359696122478512308252))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 150 true 82 2855200882786819681288252))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 153 149 true 82 3097872412762487260184642))) (fork (fork
    (finish (stop 161 157 true 86 39318972392842320641261602))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 154 156 true 82 3164507350740098729639954))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 997261577577007088140338))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 161 true 81 1723935694342360887798026))
    (finish (stop 82 87 false 80 0))) (fork
    (finish (stop 159 163 true 82 3173430276488401583603786))
    (finish (stop 158 163 true 81 1272029366326703293440714)))) (fork
    (finish (stop 154 156 true 80 934294656135503177318442))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 154 158 true 81 1337843495971865069879322))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 163 162 true 85 19919712841000369340284986))
    (finish (stop 80 79 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 85 90 false 80 0))
    (finish (stop 154 168 true 81 2034037563663103675883654)))
    (finish (stop 84 89 false 80 0)))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 82 86 false 80 0)))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 80 82 false 80 0))))
    (finish (stop 166 167 true 87 77522368182788095828033606))) (fork
    (finish (stop 154 153 true 81 1606935605432905203974182))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 156 true 82 2511129461120887764811798))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 157 true 83 5570442823493094154960950))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1021365438477649288921102))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 1036916929017421097861166))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1741276464856486712967198))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 950957327115837950132286))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1284483683340543498125377))) (fork
    (finish (stop 150 147 true 80 1196937564811032535236641))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 156 156 true 83 5583521112767678875959313))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 155 153 true 82 2586274371286299014332465))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 163 164 true 86 39510889076817926043813897))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 73))) (fork
    (finish (stop 152 149 true 80 981194628565083816460329))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 156 true 81 1781720976650956162727961))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 1143253681329966260682809))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 157 158 true 82 2946756685310658613346373))) (fork (fork (fork
    (finish (stop 159 164 true 82 2953175384613116870393893))
    (finish (stop 156 160 true 80 1118149581625618094341925)))
    (finish (stop 83 86 false 80 0)))
    (finish (stop 82 83 false 80 0)))) (fork (fork (fork
    (finish (stop 153 157 true 80 1062036242639926172057621))
    (finish (stop 81 82 false 80 0)))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 156 155 true 81 1866052229190146253127733))
    (finish (stop 81 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 160 163 true 83 5548265013674959684317197))
    (finish (stop 82 85 false 80 0)))
    (finish (stop 155 156 true 80 77))) (fork
    (finish (stop 159 160 true 82 2659940588254242954805293))
    (finish (stop 82 83 false 80 0)))) (fork (fork
    (finish (stop 156 155 true 80 1000709773872537431703581))
    (finish (stop 83 84 false 80 0))) (fork
    (finish (stop 159 162 true 81 1762664506674884770791485)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 91 99 false 80 0))
    (finish (stop 160 176 true 81 1724693336747585671520381)))
    (finish (stop 90 97 false 80 0)))
    (finish (stop 89 96 false 80 0)))
    (finish (stop 88 93 false 80 0)))
    (finish (stop 87 92 false 80 0)))
    (finish (stop 86 90 false 80 0)))
    (finish (stop 85 89 false 80 0)))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 156 155 true 82 3248988140214315907022915))) (fork
    (finish (stop 156 156 true 81 1606719598159245957136419)) (fork
    (finish (stop 82 82 false 80 0))
    (finish (stop 157 159 true 81 1391526997753601689722595))))) (fork (fork (fork
    (finish (stop 156 158 true 82 3127656703691941325307923))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5315498290978499359408179))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1987397897612077546807307))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 159 158 true 83 5284234160607458230272043))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 3257594466655800284676123))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 984066926885137381589051))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 80 862450054867420333562887))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 155 154 true 81 1924837467397447506460711))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1688998860726207470632983))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1829776067458049333264439))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 936256197688753632313359))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 155 153 true 81 1390957810500634715095087))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 157 153 true 82 2443732278621580243763231))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 4873482210321473860534335))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760190 0 data=true.
Proof. vm_compute;reflexivity. Qed.
