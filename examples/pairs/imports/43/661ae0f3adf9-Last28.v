(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 157 157 150 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 500636736081276838058429166141664370098240))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1440654484836040022541852656694857465593888))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 965126029008492636454053616521079104208992))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 547621512516500377396525494059895988682768))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1521752688234816849281017181671393907966032))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 580655920644846465086271565924441115328560))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 274 272 true 143 5868828714637493120698855393462741857468528))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 935788555400720652918125440990700762241032))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 271 269 true 141 1563609545616800138655270095888748615041096))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 634042683734412321533953328882961428250664))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 827766204397027251220415186943028926349416))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 472127849898099708160034950730207994052632))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 917199795219650310006473647915417666060376))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 993164217308119069357342416838755233038392))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 585285671104014157157004324782641323704440))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork
    (finish (stop 268 272 true 139 132))
    (finish (stop 277 280 true 143 5846889307930550094638433775425990048948612)))) (fork
    (finish (stop 270 270 true 140 762477883702924441672573267051173950521412))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 530140619226505975064401328388074706567204))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 894130582225248677710245726235262430740580))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 607895854765342596441898117248396495421460))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1763167111810621421752611097018691867377748))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 601256697742836321696182493803615906431028))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 594643436194339964902247126487014949519476))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 660940382123231468533689228460547465019404))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 791398402547731123009059521083789130334284))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1621347161203696106285385066719818354262060))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 271 true 141 1511314951243504143585280878046968138432620))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1484841350806094088350383297575916465553436))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1007441998096411464519353877375917360152668))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1105796702828716889783168894860654886780988))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 271 true 142 2874705435748088139338588683583577850380412))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 266 265 true 139 645612453836056482371705346183810867265602))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 733175316538612111415962312156484246437922))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 275 273 true 143 6006837655538802452042181470172013567934562))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 266 true 139 445821284837836916239922813911636996259858))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 485272990083179694516828164526738562351186))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 604591939207046926789897349408463853191218))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 529755842352103511650574881032369648697458))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 140 146 false 139 0)) (fork (fork (fork (fork (fork
    (finish (stop 146 157 false 139 0))
    (finish (stop 276 292 true 141 1626687940389558572339365892825463370309898)))
    (finish (stop 145 153 false 139 0)))
    (finish (stop 144 152 false 139 0)))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 142 149 false 139 0))))
    (finish (stop 272 276 true 139 138))) (fork
    (finish (stop 275 279 true 140 729134183057014014979392541793921945043018)) (fork
    (finish (stop 143 148 false 139 0))
    (finish (stop 278 284 true 141 1678267986430675392599822628816678334150602))))) (fork (fork
    (finish (stop 285 285 true 146 44972355392448688452376225465924422278840362))
    (finish (stop 140 142 false 139 0))) (fork
    (finish (stop 277 277 true 142 2812956829394788340525261664093273570934890))
    (finish (stop 140 142 false 139 0))))) (fork (fork (fork
    (finish (stop 274 274 true 141 1755910754807637067748768508523003059896346))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 881823237443052972993629924330717921149018))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 141 1594697872605473395041175787596768690044986))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 869761729849918712612385496595599548481658))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork (fork
    (finish (stop 140 144 false 139 0))
    (finish (stop 269 275 true 139 480660741529931818890712361175265896113414)))
    (finish (stop 139 142 false 139 0))))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 273 272 true 141 1581350129272790088464166744798098511364166))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 735401256842056149711075208893090416820262))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 632159990319567401087535902191818226270310))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 802525866365153866591841897517600124960790))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 563897826557185545004092507137573698666582))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 139 604466315818894789305827648930534861570102))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 853768458604634604829606890046306442543222))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1562322003040526559602582977074473746300942))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 1102007942975954148217129802894174997971022))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 909346801666865584167617882867385585631278))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 787474541542857710584402416721884537159790))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 2823459258347734112686733380975997751394334))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1832465819574368970484835801660185919881310))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1744733794530722052545202188292635226013758))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1568021146771684439639230191045587918389374))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 265 263 true 139 636509985599397100043028486045097414099009))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 141 1737409041392432114600378867433601931149345))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 268 264 true 140 964252264100841537125896876068301617234017))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 758859616916955796045312002332724257882129))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 531178376334764414900980701553986778431569))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 271 267 true 141 1644969964560104918887010180420939680841777))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 920272393689745515782730164886252642369649))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 969282450075833455550718400558437530253321))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 268 267 true 139 510714993792077313194994902872226858532937))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 843900959642295946689234417522249243295785))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 503547474728399759523841031346807411572841))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 539912569907761809577636371411664029876249))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1566984985381139935344930257484605814734937))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 907779285199614223490823002298216871886905))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 748621207226064619619424136349890065203321))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork (fork (fork (fork
    (finish (stop 271 280 true 140 958235145249362713112862894527859283460229))
    (finish (stop 270 279 true 139 556449332377738905450523567075913809393797)))
    (finish (stop 141 149 false 139 0)))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 139 142 false 139 0)))) (fork
    (finish (stop 273 273 true 141 1549498310435419614529445163424185837420613))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 505359978660898273788398166626043632287781))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 270 true 140 1066900337412718443987324636800084399358053))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 481019137005339768133866284263562956242965))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 279 279 true 144 11585517314426926951982319255396947452756053))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1483963571897507563991638146140811630215221))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 277 true 143 5908152595664794071882841621534075571404917))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 1031629461536184920247490462368027392606221))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 633344071354514930078198024751671073046605))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1072087069581160439205822699427228949676077))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 272 true 141 1704045035264342235661095478945256419885165))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 3176761528582669042600704336824090130120733))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 1093714596367627271948063786312553719660637))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 517497962636550972106013603622802304270397))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 609786001522321726526367296517728634929277))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 269 267 true 140 1050163493589239185415159951732497362976835))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 864018041928916986142902840571625042083875))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 266 true 139 561488818701066625250466080559562376609891))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 274 271 true 142 3024782423992890864240976879563978999595027))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 1060330119984269035489649382274275414638675))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 578306505881023324568584047847358735581235))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 277 276 true 143 5946923517845848498063699865868332661997683))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 615957039572110033544493735066901182437387))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 272 272 true 140 778514898926385708660373152559203214164043))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 790545693134520563815941171153974887186475))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 466427038334361516070919032941712171335787))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1543655804394593817885253213512193118568475))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1764219842391082351190862562910960814653531))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 278 275 true 143 5648294640242513995680882573053347607085115))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 803066385933414773773564073538972979036283))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 139 142 false 139 0))
    (finish (stop 271 274 true 139 135))) (fork
    (finish (stop 280 282 true 143 5707269199395587961929075330788180491239495))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 931486318685931394339467721732820232568871))
    (finish (stop 142 143 false 139 0))) (fork
    (finish (stop 273 275 true 139 458153585464781841255743156533109886812263))
    (finish (stop 142 143 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 280 294 true 139 694359907363548121468675489451364789813271)) (fork
    (finish (stop 151 166 false 139 0))
    (finish (stop 283 299 true 140 722776184284274797166497601197990904774423)))) (fork (fork (fork (fork (fork (fork
    (finish (stop 280 303 true 139 151))
    (finish (stop 283 306 true 140 891093163984791061391943009127182008049815)))
    (finish (stop 154 174 false 139 0)))
    (finish (stop 153 172 false 139 0)))
    (finish (stop 152 169 false 139 0)))
    (finish (stop 151 167 false 139 0)))
    (finish (stop 150 157 false 139 0)))) (fork
    (finish (stop 278 282 true 139 582681740715384262103747194624426377216087))
    (finish (stop 147 153 false 139 0)))) (fork (fork
    (finish (stop 282 286 true 142 2810763678107089964085902733014962897158199))
    (finish (stop 145 149 false 139 0))) (fork
    (finish (stop 276 279 true 139 669712916484288873740362534023407689793655))
    (finish (stop 145 149 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 282 true 140 1138145876103716873229689058135072843989007))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 274 278 true 139 143))) (fork
    (finish (stop 276 279 true 140 960085413683713510432883998772148956037199))
    (finish (stop 143 148 false 139 0)))) (fork (fork
    (finish (stop 280 282 true 142 2931538487117344833806982958663754896637999))
    (finish (stop 143 147 false 139 0))) (fork
    (finish (stop 274 276 true 139 576333486705902221867481297207535738028143))
    (finish (stop 143 147 false 139 0))))) (fork (fork (fork
    (finish (stop 275 278 true 139 454294499445561597553487609966746939686943))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 275 278 true 139 532376531557662249216935118861978700873823))
    (finish (stop 144 147 false 139 0)))) (fork (fork
    (finish (stop 276 279 true 139 683727704862799067965328245457675637227583))
    (finish (stop 145 149 false 139 0))) (fork
    (finish (stop 299 303 true 150 713720486545185487052766583113258190363426943)) (fork
    (finish (stop 147 153 false 139 0))
    (finish (stop 278 283 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024907 0 data=true.
Proof. vm_compute;reflexivity. Qed.
