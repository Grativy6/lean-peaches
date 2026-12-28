(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 90 90 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 155 150 true 84 10351427330450262308421696))) (fork
    (finish (stop 150 146 true 81 1826586443531466775199776))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 1141577530629361801101328))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1865841456223985686544432))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 868506131384415767752712))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 154 152 true 82 3230545301799422262247464))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1445243239621086792384536))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 152 true 82 2728052087572758169387064))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 150 152 true 80 1122444350186901172189956))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 153 152 true 81 1511157274518286468382788))) (fork
    (finish (stop 163 159 true 86 39000320970479794619678756))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1147751874507861009629204))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1650596212971456969048116))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 1052190950818271489490956))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1275728805291800355930156))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1462725414011119989686300))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1308095515754891724193852))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 79 false 80 0)) (fork
    (finish (stop 160 161 true 84 10238090534861390823292994))
    (finish (stop 155 157 true 81 2019764814310581607752898)))) (fork
    (finish (stop 154 154 true 81 1690817925097915529822242))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1840017507278566222462994))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 930873434505586675810354))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 157 true 82 2688981561100615158546442))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 154 154 true 81 1326808375912101482332202))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 958912697634196759248922))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1668175960073702171738170))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 151 153 true 80 1014619166228484860304390))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 70))) (fork
    (finish (stop 154 153 true 81 1712560031111510558244902))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1571167644910993476157462))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2419253591778860275335222))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 160 true 84 9679264866669214942101518))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 985848052124066418524206))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1040928274960030132863006))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 925583830642450461884478))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0))
    (finish (stop 154 154 true 81 1737830865696029438640193))) (fork
    (finish (stop 154 155 true 80 1080989302658438845693985)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 88 95 false 80 0))
    (finish (stop 157 172 true 81 1724693336747585671520353)))
    (finish (stop 87 94 false 80 0)))
    (finish (stop 86 92 false 80 0)))
    (finish (stop 85 91 false 80 0)))
    (finish (stop 84 88 false 80 0)))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 82 85 false 80 0))))) (fork (fork (fork
    (finish (stop 154 157 true 81 1605063946374915999924241))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 154 true 80 919978326287051971887153))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 157 true 81 2068402173899517178552329))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 155 true 80 73))) (fork
    (finish (stop 159 158 true 83 5093116789454924173803561))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 162 164 true 85 19503966811403130939375641))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 157 true 82 2777341787737710091305017))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 156 true 81 1971493880317428137475589))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 157 158 true 82 3022314549036572936765509))) (fork
    (finish (stop 157 157 true 82 2911578650162535300333605))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 156 true 81 1511293009582542674722837))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1905290408397164748210229))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1906967904446500103651341))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork
    (finish (stop 153 152 true 80 980400049343686189776941))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1330111010891349069135901))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 157 true 82 2653969963372740610097213))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 79 81 false 80 0)) (fork
    (finish (stop 81 83 false 80 0))
    (finish (stop 153 157 true 80 916740163056095452036483))))
    (finish (stop 157 157 true 82 2871198821584744289927235))) (fork
    (finish (stop 153 152 true 80 925478154158230550347811))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1914339191370482221842451))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 2930957049011526382387251))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1013090442344864760627211))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 157 156 true 82 3201074504923145366929451))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 151 true 81 1912727790877914592968731))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 2883004737791918402961467))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 156 157 true 82 2782059418081420700416007))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 153 152 true 80 1118482213625886219960359))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 160 161 true 84 9884746029484767902171159))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 948457793293850305888311))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1114932883728868760354831))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 153 151 true 80 1173075430443103675220015))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1083836521276592514662431))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5175713665225131154210879))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760176 0 data=true.
Proof. vm_compute;reflexivity. Qed.
