(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 91 91 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1472197751034611895369792))) (fork
    (finish (stop 154 150 true 83 5467366296883315433537568))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 1145117712394961868029968))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 2027387732081986888532016))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1165465698858960289218568))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 152 151 true 81 1433137595109844937867304))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1566818583856726985932824))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1911539242952133858820152))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 81 1578651396078557756460036))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 150 true 80 68))) (fork
    (finish (stop 153 151 true 81 1248004090464054718496804))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1480258971334069524103188))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 889164481463800924471348))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 1039209099443198595170316))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 155 151 true 82 2988342425496139042127916))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1396719044119926417653788))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1062015949811606305636412))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 153 149 true 82 2917241894792723330760770))) (fork
    (finish (stop 152 149 true 81 1944009380087273598484514))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 81 1866966884777302907944978))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 153 true 82 2899512646197247937085490))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 158 161 true 83 5108454416956503599013898))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 153 152 true 80 74))) (fork
    (finish (stop 159 158 true 83 4946066015741465996558378))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 156 161 true 81 1886365915476727917707290))
    (finish (stop 82 85 false 80 0))) (fork (fork
    (finish (stop 84 87 false 80 0))
    (finish (stop 158 165 true 81 1515256745890960926543194)))
    (finish (stop 83 85 false 80 0)))) (fork
    (finish (stop 156 157 true 81 1842568019782038452174906))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1821767912710181596370950))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 70))) (fork
    (finish (stop 154 153 true 81 1545446290618334148821030))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 1122163499231184586539030))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2703758302088434993332278))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 156 true 83 5604282042753114763165710))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1239438731658979511894062))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1608830588274802557976606))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1761295124157787988295742))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1793318671869747769901121))) (fork
    (finish (stop 154 151 true 82 2924828009302022135218209))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 2913581035508959253889041))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 153 152 true 81 1895085017454362581008433))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 156 true 81 1595704904568359957151753))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 73))) (fork
    (finish (stop 156 154 true 82 3249546379191420756951081))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 148 true 80 1090112101345451143331865))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 156 true 83 5232183760520774519095353))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 82 86 false 80 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 89 100 false 80 0))
    (finish (stop 158 175 true 81 1724693336747585671520389)))
    (finish (stop 88 97 false 80 0)))
    (finish (stop 87 96 false 80 0)))
    (finish (stop 86 94 false 80 0)))
    (finish (stop 85 93 false 80 0)))
    (finish (stop 84 88 false 80 0))))
    (finish (stop 156 158 true 80 1057810092162800527867973))) (fork (fork
    (finish (stop 159 164 true 81 1584359117147873409499173))
    (finish (stop 160 164 true 81 1990939099276342751420325)))
    (finish (stop 84 86 false 80 0)))) (fork (fork (fork
    (finish (stop 154 158 true 80 980831074263844765302805))
    (finish (stop 82 83 false 80 0)))
    (finish (stop 82 82 false 80 0))) (fork
    (finish (stop 157 159 true 81 1268657890134775499325493))
    (finish (stop 82 82 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 157 true 81 1638598888115466026221581))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 154 154 true 80 77))) (fork
    (finish (stop 154 153 true 80 1175369242648862802313261))
    (finish (stop 81 82 false 80 0)))) (fork (fork
    (finish (stop 154 152 true 80 1161600693709043209863197))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 154 152 true 80 1170814846358345241067581))
    (finish (stop 81 81 false 80 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1896467911004743881436675))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 165 166 true 86 39290089137475448177950787))) (fork
    (finish (stop 155 155 true 81 1221350938982527805685795))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 1066770324646423880007699))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1815931065454789935497267))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1668316018803085410697227))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 155 155 true 81 1649044160512824365285419))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 3169572010025463555555355))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5025077553119218955714619))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 80 1132732774121018955702279))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 157 155 true 82 2727726137262743043964967))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 157 true 82 2977898540541713452105751))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 1186888877975573901606967))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1428461306605464077729807))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 159 158 true 83 5350846359906587022196783))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 157 153 true 82 2655831902449817052250143))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1907245763268977960681535))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760194 0 data=true.
Proof. vm_compute;reflexivity. Qed.
