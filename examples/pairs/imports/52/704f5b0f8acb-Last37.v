(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 151 151 145 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 525008719512438443999700852697217485504576))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 1122955496836725350656660562442124309561376))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 558945898454007373904781259211759287271520))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 574709545932215154605191137817217410793488))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1045450209302603409611290157663352499732560))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 988283365414400277267603608850605289766960))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1064456412848526910348351924328982179217520))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 909669969286046820637831412285254744682504))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 273 272 true 142 2936017696094999834008164613896522440900680))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 482210973597607854216909543356211096715304))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 961549616795227269120569565676638956421224))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 791382333535154220945828801346175686934552))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 938835629459297697796728809908461983760472))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 595971394183311391553727540838135649796152))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 275 271 true 143 5907301889747491725724183185015496150876280))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 271 271 true 140 1065758788375865068034328714532833525235780)) (fork (fork (fork (fork (fork
    (finish (stop 143 148 false 139 0))
    (finish (stop 274 284 true 141 1502607612696650536865143040284978985365700)))
    (finish (stop 142 147 false 139 0)))
    (finish (stop 141 145 false 139 0)))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 139 140 false 139 0))))) (fork (fork
    (finish (stop 272 271 true 141 1770346125917186757560767893546572437258276))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 677652029895220756860722615760783019081828))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1768185250293182748717299999224657227022356))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 864444241265186611019281005202956305301588))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 767832160432255321210709371901505114734644))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 274 271 true 142 2985594952068448961119715883780405316288628))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 884294268334287175473668265918403047882764))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 642573209039170053432548453894033005084748))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 1007104498734518440118042706531398459588652))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 777247129036289621629312299248322495905900))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 865758461011802257878128229535630449704988))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 865227998947133015623225681329737770729564))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 546298291556920580310052028277115051835452))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 566229858556441603203055346766462303862908))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 134 false 139 0))
    (finish (stop 266 266 true 139 130))) (fork
    (finish (stop 273 270 true 142 3209163615673079394895854167277348176527426))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 1046645114384680155485527729016611587227682))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 269 true 140 787200712462762176453916062888566271770722))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 273 274 true 140 1133507516169351339719428740496375074127890))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 142 145 false 139 0))
    (finish (stop 275 282 true 140 1023210223901030504108426963294407175658898)))) (fork
    (finish (stop 275 278 true 141 1506310583899116180145766995408676987076690))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 959874248222489997083446496158043057684530))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 276 true 141 1760413606881593163083327224950564992319602))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 272 true 139 621692774381594762478826768458911756296202))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 281 279 true 145 22517371266951735626084059537719949011189834))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1772119801138872098410830494282370015821866))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 848709001468928532231124717935173113479274))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1124872112615648912170391425250477702381594))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 631288178387389928975529071998913224900698))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 805743000194804523321416568819965954621498))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 1012680323956712867267002831716942197293178))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 278 282 true 144 11407863577252374408709946828319468453618694))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 610470887416475859169443213178200645435462))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1139360540402910941518161125862991275753510))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 719817532325184536320500860440123113734246))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1026900922644449420400175485214266532823062))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 955734182505243383598549194261283385376854))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1052077852029831084264228380080975489531958))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 880650765591388743443213484033416131248246))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 281 true 144 11567649749526627555650548811620136250507278))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 272 true 141 1522473537606500442788701216231824033841230))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1496327157711376815177380837002550387408942))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 609655737178734804770822723425821161160814))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 2977373654280690442088840169051334117425182))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 514689625774074222351004848856515892740190))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 584377345241385624348706092693435042496574))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 134 133 false 139 0))
    (finish (stop 266 265 true 139 129))) (fork
    (finish (stop 267 266 true 139 473585114026598795364598435209203706495041))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 663100183416004004839557838455853455245345))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 459948373618979101962571161317317298618465))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 493571067424841409297341279359632554328081))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 276 true 142 3058160287343218850620861243341297676189777))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 142 3147126478164223522924164704572565153120305))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 560732171565875191152725200765142798696561))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 277 true 139 575777183711511541721408339644054163854345))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 272 275 true 139 137))) (fork
    (finish (stop 276 278 true 141 1527916436410521527910225858688514061762633))
    (finish (stop 141 145 false 139 0)))) (fork (fork
    (finish (stop 276 279 true 140 1094625710046222654838548188246221590102057)) (fork (fork (fork (fork (fork (fork
    (finish (stop 149 159 false 139 0))
    (finish (stop 277 293 true 140 891093163984791061391943009127182008049833)))
    (finish (stop 148 156 false 139 0)))
    (finish (stop 147 155 false 139 0)))
    (finish (stop 146 153 false 139 0)))
    (finish (stop 145 152 false 139 0)))
    (finish (stop 144 148 false 139 0)))) (fork
    (finish (stop 273 277 true 139 630942549878998310786060542452257825751145))
    (finish (stop 142 145 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 613945758156694804480020634141330069520409))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 273 274 true 140 941342446051946517095262315909236473725017))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 271 271 true 139 690489524242934159687153247443281885790265))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 547174046008869049249106368750283284021369))
    (finish (stop 140 140 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 274 true 139 507403251786462424243466260857684853747205))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 272 272 true 140 1078116983878388381787950276004905020817477))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 142 3052147739241162188014194254258111168643109))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 716948430042360805152631392613982294507621))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 896185046642857104706230964045950570463253))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 890591314050851342161033571685047631609941))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 276 273 true 142 3113813041492592429296298388043944809201717))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 269 true 139 621355601997633634284122033170408754118773))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 727992903832290106922408443109531498446861))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 272 true 140 759547185708233354885079977473232741597261))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 571683514658287410960895267970424848252973))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 270 true 139 580209349388111563438384685619430687768685))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 269 true 139 664977347528417945141432059357043691094045))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 272 true 141 1609899850615861268322476170517563909865565))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1560523000065695016289316667341430920839229))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 871122859317602466466238995025326621327485))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 269 269 true 139 540631139518709719307410305658781016522819))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 272 true 139 538469675627769677852973564018109362208803))
    (finish (stop 140 141 false 139 0))) (fork (fork (fork
    (finish (stop 278 283 true 142 2902641718778650734718977479626130150391907))
    (finish (stop 277 283 true 141 1598173251305479236922062039989527887241827)))
    (finish (stop 142 145 false 139 0)))
    (finish (stop 141 143 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 523381684535594550341931595280656290021395))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 278 278 true 143 5862035050547366825833061233813129464381523))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1067255020679195551377472148721027369664563))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 278 277 true 143 5716850102511428979454525709418528380026995))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 1057434513285601524788414255430953884008459))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 274 273 true 141 1507374967518256914614450824522307173613643))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 608177638181933153459341827032107307761707))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 788441388756291763767455823382355952795755))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 471227123156710040818351337756097339457563))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 282 278 true 145 22339967576548369364390755830665829934956635))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1519451708156029053892238245294820993007675))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 544451787073501541541399371890829138329723))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 275 278 true 142 3156956018338721198429000316373474824951815))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 272 272 true 140 698453533575837294485071076911923381403719))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 467623924442185148014631126966092328599591))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 940552113683624465165965837375170106359911))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 139 505850015492473802493744677929314427076631))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 274 271 true 141 1477039308033723481159681119442737582571607))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 582550632679434362261040722807447097442359))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 514506938784458956756622406436833535721591))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 270 266 true 139 584647308539233190046261751059645933813775))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 273 true 141 1409344434470941990975454027957210676461647))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 280 278 true 144 11422721037555832680987592545242504109228079))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 821808500673982087581507753088925837557871))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1505437546923502908421303932681453014351903))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 757633498463907338219641849908392754151519))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 655541717573044167111063227151264520339519))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024916 0 data=true.
Proof. vm_compute;reflexivity. Qed.
