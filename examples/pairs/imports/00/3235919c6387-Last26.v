(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 151 151 144 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 270 266 true 142 3076226669120565674022859253115334627950656))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 490306491110452811467479590031854724448288))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 859349829519151469038399335273807967420512))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 762714755956198681267682918572635686174736))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1036567199285422115202108820884311901208656))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 849355386430818845439103163530577627316272))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 900876298775252023365317812262641854316656))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 647600121854536021464922068504089415481352))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 271 269 true 141 1663513862892530599178185829214321547149384))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 767460118506022913581087037933469973872680))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 273 271 true 142 2855443779783855830678134242570923229053032))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 943514569033848961103416430195116685131800))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 540586753950018534037810525537616615440472))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 1002021290084947319856321478030477943111736))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 509062420913723941341208412717925244338296))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 283 true 140 849344787834662404804583020149693455794308))
    (finish (stop 271 283 true 140 747460910733471282070975096189186839175300)))
    (finish (stop 142 153 false 139 0)))
    (finish (stop 141 150 false 139 0)))
    (finish (stop 140 148 false 139 0)))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 138 141 false 139 0)))) (fork
    (finish (stop 272 272 true 141 1449854399374752009967920997100910796603460))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1689745136890985900650193495410950046482468))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 271 true 141 1450509493162701830368003744899264631799908))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1653908318952431120784197232335286490365972))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 527513968963824408739584601563317407842388))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1827798813505165594675087286251653632622644))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 801194832915349612224515513198098253873268))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 279 true 144 11287986907799101050375434441573466722533388))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 957810389372153489736095672109943039721548))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 477117927261289165770796494070463296700460))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 593118811683174666396026459788873394290796))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 525797737721045263217442293067084193595420))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 276 274 true 143 5955569402912353546037993149487905440268380))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 657661081591136551033293827687387565654076))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 609786001522321726526367296517728634929276))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 130))) (fork
    (finish (stop 268 268 true 139 521434201148552630629966732697939700875330))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 271 true 139 517122004259171702647485331229359684452386))
    (finish (stop 139 140 false 139 0))) (fork (fork
    (finish (stop 271 274 true 139 574281649879806092995872146260994530738274))
    (finish (stop 272 275 true 139 542654713137528044121933406055747866004834)))
    (finish (stop 140 142 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 780512628470387486452755763855456980697106))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 825848571885097447731900103266989103906898))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 681419017422489221287049335425597364502578))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 553681946276231997362843408117415851065458))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 278 true 142 2977361720885407948013137443762801616551946))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 275 275 true 142 3101441414757537389726376730679598586527818))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 275 274 true 142 2858046255974805939888371524495700794540074))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 848311645374938578942368536112090557972586))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 453335246698283502887141023518617128402970))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 855315812978417415648756973680612633215066))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 787419703108231996076854660419996079882298))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 275 273 true 142 3157820365026308940940116356966809002311802))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 929134144792182454502405497984487660935686))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 279 279 true 144 11266602783511810606513326660392731713470534))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 653276322895425791367653994542835360071718))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 662399561166745710490749701413204855357542))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 944619921295965668550673987237238710206486))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1118078266599504641071327405418918793183318))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 745323493845238015589148682375808233242678))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 882692459792914374223993731678006740516982))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 629501796819663868232794371480724041629710))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 272 true 141 1477472350890364907513460213121750336012366))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 561720861993380296998296947457921868890158))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 274 true 143 5965091406092236728214549100768244411662446))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 662413375025245806828797466009975880941598))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 500654936770316116167650146038117642010718))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1056441428342654870316266384987064096522302))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 269 266 true 141 1688737508687408102351416449631510952149057))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 272 267 true 142 2875569745416665281638092548080916838219809))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 268 264 true 140 928161413443179023178263818310823759052897))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 754954889387353036362342275968099179036689))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 1007468274145016603511580513197423327182929))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 504689914710468953274868777136666164854833))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 977269690149002708412845411631073817788529))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 1009034877720715236660360484685690330339337))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 270 269 true 140 1099987252442083205810819284569730156855369))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 585318118952078544938894822839304610381865))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 270 268 true 140 1050274484746936394253441438485130162208873))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 684824942447759736821574132854270745116697))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1825859007078014094789526956849562954760281))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 745684678298557313905668793362777223725113))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 278 274 true 144 11496099484056985049646647737474857255829625))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork
    (finish (stop 269 273 true 139 133))
    (finish (stop 270 273 true 139 652474405110087116117142075965713131103109)))) (fork
    (finish (stop 271 271 true 140 711486524756845180127086413737705777135685))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 661976275542436923342561090167953543921701))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 269 true 139 587705267161275025861123557613192983085157))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 765729804424941911169037649993521208229909))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1134267763627837766583562393670902033154133))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 464234005591306625212956158194088339832885))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 611657554540386888075415856858603360092277))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 920468466354109148910829803875159633559565))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 271 true 140 760429788733066371765971432033184554942541))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 279 277 true 144 11483686938308744664824490990142141807722541))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 269 true 139 660943999396095783726816118846738256625773))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 273 271 true 141 1598062809418954055998863735849961499131933))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 921996457223631710340351558572856475385949))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1022322396333931036429423397169269825339453))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 275 272 true 142 3223154579475129125925084281593708498911357))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 275 276 true 142 3000091315223989033486332600624051438747715))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 280 279 true 144 11217055658528829952213394375003748536680483))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 272 true 141 1742666147024804339386228273917330708234339))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 274 275 true 139 651725133504218668145465218701706408755219)) (fork (fork (fork (fork (fork (fork
    (finish (stop 274 287 true 139 147))
    (finish (stop 277 295 true 140 891093163984791061391943009127182008049811)))
    (finish (stop 148 164 false 139 0)))
    (finish (stop 147 162 false 139 0)))
    (finish (stop 146 150 false 139 0)))
    (finish (stop 145 149 false 139 0)))
    (finish (stop 144 147 false 139 0)))) (fork
    (finish (stop 277 281 true 141 1752119795577143589235629200007457578942547))
    (finish (stop 142 143 false 139 0)))) (fork (fork
    (finish (stop 276 278 true 141 1649007843747456444536740972677871035220019))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 272 272 true 139 614560588483181144341837771478255632646259))
    (finish (stop 141 142 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 277 true 141 1617805036167291079806012825922241768095755))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 271 274 true 139 139))) (fork
    (finish (stop 275 277 true 141 1769783215085444879279702254979537881268299))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 271 272 true 139 464192341020512860127742095955923910524971))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 277 277 true 142 3147897844191274017063373550237698765095019))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 279 278 true 143 5588115182143979922493470383126775041359899))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 281 279 true 144 11403769570750412962433622366539492060299355))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 140 996722327155392052189617065835086219313211))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 275 275 true 141 1426463682132574038838466354353972342423675))
    (finish (stop 140 140 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 140 143 false 139 0)) (fork
    (finish (stop 272 277 true 139 135))
    (finish (stop 275 280 true 140 930872107813238797166631949215512241095559)))) (fork
    (finish (stop 274 275 true 140 826219525024385394098997694541820764094535))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 278 277 true 142 3024784495701615588973721751709780438679591))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 278 277 true 142 3052774977425583906612057021680003347120231))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 483706250033240304749221905867527036076055))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 276 275 true 141 1447781058919923968506467480505868364021847))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 139 530744196640787707566293134730436932534327))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 274 273 true 140 1116976869417980506318527148894779154104439))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 280 285 true 143 5781076321358369882298833126391114597007375))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 281 283 true 143 5738648052704131274425587089627066350436431))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 277 278 true 141 1816954984190036891846345512104628313915439))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 275 true 139 655028270200855015634457725524960583090287))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 274 275 true 139 528571254705217798399919291339633279893535))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 276 277 true 140 721592191551842218590007933587881803645023))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 277 279 true 140 729869189447956282889407126818570077470783))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 278 280 true 140 854789305705397420219997013868601747177599)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024905 0 data=true.
Proof. vm_compute;reflexivity. Qed.
