(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 92 92 85 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1284483683340543498125376))) (fork
    (finish (stop 152 149 true 82 2446784205931768694439968))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 2029665094246393191596048))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 155 151 true 83 5238304904515508794032176))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 82 2513834367698454113871880))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 152 151 true 81 1587892508902779237957672))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1269975615778146238857240))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 156 154 true 83 5053596795917926225936440))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 155 157 true 82 3227159004717605553476484))))
    (finish (stop 153 152 true 81 1662273001970115115221060))) (fork
    (finish (stop 151 149 true 80 883801796016604427845668))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 84 10398758039972580704649236))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1125084322964505712656436))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1368981940660209764073484))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1850752015349566622662700))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 83 5105261934926487632216092))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 150 true 82 2526466068335260189327420))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 151 150 true 80 1133367955888714851287106))) (fork (fork
    (finish (stop 159 160 true 83 5035046856000925018882082))
    (finish (stop 158 160 true 82 2994380678624314523067042)))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1658212305023944921972754))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1000992634227898076626994))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1012799233947075202105354))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 160 158 true 84 10397426825631978261315626))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 3080011402862588782968858))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1965685048494489820201018))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 151 153 true 80 1052839935956518039035398))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 162 161 true 85 19947276023641381382651974))) (fork
    (finish (stop 154 153 true 81 1797309089013382885933094))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1393736745494754734637078))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 956246210403033784778806))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 82 2435596875218604902318094))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 160 158 true 84 10420731267175928872042542))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 156 152 true 82 3273222505216940947013662))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 1114478489957236270432318))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 150 146 true 81 1284483683340543498125377))) (fork
    (finish (stop 151 147 true 81 1502342868442310774882337))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 3054463504589270964764689))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 148 true 81 1222870004392482152906801))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 150 true 80 915346696234276662741001))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 151 148 true 80 940511041223815176650793))
    (finish (stop 78 76 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 946297158768763833679897))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 153 152 true 81 1930588388512000487981113))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 79 false 80 0)) (fork (fork (fork (fork
    (finish (stop 83 87 false 80 0))
    (finish (stop 152 161 true 80 1003140142507522225436805)))
    (finish (stop 82 85 false 80 0)))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 80 81 false 80 0))))
    (finish (stop 154 153 true 81 1360041547066457821544517))) (fork
    (finish (stop 154 152 true 81 1362933315117852846456869))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 1280101083564417736507413))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 152 true 81 1809098023956158324146229))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 159 true 83 5580043167800976464871437))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 152 149 true 80 925481250746362960543789))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 148 true 80 938414730669077387280413))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 1005864060851234430517309))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 154 152 true 81 1586715138244200791801923))) (fork
    (finish (stop 153 152 true 80 1167887253666013347053603))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 160 true 81 1469832240400656237068307))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 158 159 true 81 1531211635899881167519795)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 90 98 false 80 0))
    (finish (stop 159 175 true 81 1724693336747585671520371)))
    (finish (stop 89 97 false 80 0)))
    (finish (stop 88 95 false 80 0)))
    (finish (stop 87 94 false 80 0)))
    (finish (stop 86 91 false 80 0)))
    (finish (stop 85 90 false 80 0)))
    (finish (stop 84 88 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 153 155 true 80 1184524829916783454134283))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 154 153 true 80 75))) (fork
    (finish (stop 154 152 true 80 1176919793755154003525675))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 155 159 true 81 1522867449245321098428443))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 156 156 true 81 1878911564371760089399355))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 81 84 false 80 0)) (fork (fork
    (finish (stop 84 88 false 80 0))
    (finish (stop 161 168 true 83 4993083587944281444917895)))
    (finish (stop 83 87 false 80 0))))
    (finish (stop 157 158 true 81 1964504456873772408897607))) (fork
    (finish (stop 157 157 true 81 1868477212088013254819879))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 156 159 true 81 1622746350201557512880151))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 157 157 true 81 1698370650020182323363895))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 164 true 82 2675069050207339098898447))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 156 157 true 80 79))) (fork
    (finish (stop 158 157 true 81 2038954268035954912526383))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork
    (finish (stop 158 158 true 81 1774629090269146554302495))
    (finish (stop 84 86 false 80 0)))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 168 170 true 85 19773138759585563215396927)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760185 0 data=true.
Proof. vm_compute;reflexivity. Qed.
