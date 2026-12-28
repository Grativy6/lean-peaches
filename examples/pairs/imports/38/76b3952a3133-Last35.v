(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 155 155 147 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 580739737320677362813259262545752074747968))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1490616275540990986410944045735542981132320))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 618818899201543924736095650308803885269088))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 497600007231454931236117385749311838486544))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 938308554360032580007228691672296813756496))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 1117779910092384107401168824251705548865584))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 876492940420573526592770375548859213414512))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 276 true 143 5849155655632222068125084801479971659894792))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 271 269 true 141 1468585510645150758212611319983590032277576))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 271 268 true 141 1759147961884314060442192512849721627246632))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 979488462442591810955069063322476149211240))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 653986445614730691205163993830391598284824))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 599723702939054866288794346108840268791896))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 834228690304182487475642368733971524616248))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 735009912549227081080889152052619336745080))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 139 false 139 0)) (fork
    (finish (stop 138 141 false 139 0))
    (finish (stop 272 277 true 141 1607215642274877073356335662562043897841412))))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 272 272 true 141 1594894392161184392988251368490379134369860))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1510268175429214266104038736831104113704996))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 653091161838802422619185153402681289605220))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1669700540666511589491324440713503763857428))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1646164620202582716764389193315146612605012))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 276 276 true 143 5794823058353380483363308380835448266686516))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 524375127425166172197060270052354813853812))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 273 true 141 1566157922784167192287277250201762450702348))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 542212934098086741388144065729195820449868))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 674927894888963534366060180978290776866860))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 271 true 141 1624759908385761466132065647317184566788204))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 280 277 true 145 22723113737590143426583701049919853561905180))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1700683590124331043268675365713285113446492))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 630221168997680721772936792259402749968444))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 609786001522321726526367296517728634929276))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 266 265 true 139 448751774175860200404421177756651079336002))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 465424334820642295754058520676269811564578))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 267 265 true 139 568310754923767725590857726441494545432674))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 269 true 141 1591163415759164950338352600139590473351186))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 984847182940384309097929376152505076940882))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 459975395851134562857012779249249160265778))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 938403063552251768289138093188476542386290))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 279 true 142 3069092073775693879317481315041296381909002))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 270 272 true 139 675374849135962034896509992362295708090442))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 271 true 139 563299205367046847825976339338125851492394))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 275 true 141 1613964811679056047402693033618956233998442))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 281 281 true 143 5695604439122334731552941263783896585076762)) (fork (fork (fork
    (finish (stop 145 149 false 139 0))
    (finish (stop 288 298 true 146 44990197270465212751368079603130643348507802)))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 143 146 false 139 0)))) (fork
    (finish (stop 280 280 true 143 5577274937134172464620225549596846505066586))
    (finish (stop 141 142 false 139 0)))) (fork (fork
    (finish (stop 277 276 true 142 2818057307137978837641256131496497796612154))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 273 272 true 140 948707238975576436135888405519769773539450))
    (finish (stop 140 141 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 1130908856899456861769129729911167816834566))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 597717489494283007381692012363586585231430))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 928327295164889137773370649449817496879142))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 469213853096571187290531549462027510480998))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1001519646428824117311554485244170571087894))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 741933225166164114079248916369894319063126))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 139 577419086663204385935144567768709098111030))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 948026674241734559208961656304906237116534))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 647437553444563011051512858875696109715470))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 279 278 true 144 11229784149878985911585444076587091713065038))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1493049983515568296205932060548342959046702))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1579443202939464221735092605114576919330926))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 479717775017506374076806652594274024030238))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1618020869819120122789480645922291063980126))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 277 273 true 143 5796579997490992228235319972854863979610174))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1568021146771684439639230191045587918389374))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 268 265 true 140 1034373029030663597076554395102557893558337))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 704148184519739323282337949972883010748449))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 269 267 true 140 800227971747617751729112854861917953458273))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 140 721796770146693610548370645230670358511633))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 482601766084602664035114894254822295339089))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 274 273 true 142 2823814002080435026320578099604488686927921))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1647785460342745671340441845118890835705969))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 277 true 142 3025737470168054244052029057945712171773961))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 277 277 true 143 5910030658713124030922815073792695568695369))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 612609655589650510480719013454467771138089))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 273 true 141 1480311912854692160929809397441077480259689))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 496217627621317603529252377309433160531993))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 272 true 141 1804466512668911635607088506518106013696089))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1116658970416137340688562334845229187727417))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 963679663120097728528276888246767574843513))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 139 142 false 139 0))
    (finish (stop 271 274 true 139 133))) (fork
    (finish (stop 274 276 true 140 758374587718196499057153376037866261446725))
    (finish (stop 141 145 false 139 0)))) (fork (fork
    (finish (stop 277 285 true 139 678276399062554255396599736628226138570789)) (fork (fork (fork (fork (fork (fork
    (finish (stop 153 167 false 139 0))
    (finish (stop 281 301 true 140 891093163984791061391943009127182008049829)))
    (finish (stop 152 164 false 139 0)))
    (finish (stop 151 163 false 139 0)))
    (finish (stop 150 161 false 139 0)))
    (finish (stop 149 160 false 139 0)))
    (finish (stop 281 291 true 140 737936751584805026596046740213509288634277)))) (fork
    (finish (stop 277 283 true 140 1111451258498297809209030810971568118693989))
    (finish (stop 144 148 false 139 0))))) (fork (fork (fork
    (finish (stop 274 274 true 140 752019734134919890113567557708316846063637))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 276 275 true 141 1679971257122441813013357371902089207218261))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 278 280 true 142 2958302534282133131145705541230374705692725))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 274 274 true 140 900642354647993878171686742220032513671285))
    (finish (stop 141 143 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 275 true 139 523712564197548903213524437357327975350285))
    (finish (stop 140 139 false 139 0)))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 277 279 true 142 2991087447088752049110466557433301237235789))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 283 282 true 145 22470028863107989186839267275417568684277805))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 272 true 139 619862546651368227529882831889948857073773))
    (finish (stop 140 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 453010592465986703564440242383347859324957))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 273 273 true 140 811467462062473626040194433536182903111773))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 279 278 true 143 5819381177528697520858928423430399163629629))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 279 278 true 143 5792967014462056402000489316918422031827069))
    (finish (stop 140 138 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 138 139 false 139 0)) (fork
    (finish (stop 270 273 true 139 131))
    (finish (stop 277 281 true 142 2796613272777215558644420644384812779709827)))) (fork
    (finish (stop 270 270 true 139 617375231563248337997744765444068112072771))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1501637325583993895718042955005084928311331))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 286 284 true 147 89485347353760270099137179942142874436501603))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 598959110305590196788514035953768616427539))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 970690931450706249339719730146137490849875))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 498999618035662492706935970449147150991411))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 280 279 true 144 11557520451286214442301786854116291417997427))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1604440257082772354663271342664753897701387))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 270 270 true 139 511021395208442366754035921640537966248011))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 502795698200544242735238226958832296263723))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 507400553611993850271110427940809743532139))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 276 274 true 142 2928331754351367986994493973289401384435739))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 595876861313470945905267786387023741321307))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 522974288626140781292140096488583389511739))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 827566716351722343142927045274060290261115))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 139 609291945841377802748933337515204170000391))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 272 272 true 140 706384606414254769133804986484286205984839))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 662768679726494223972596011968281052184615))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 272 true 141 1443667194698832878384213363109665385218151))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 139 631690693657706664348665693880968498118679))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 924597115927747898890148629276788835483735))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 280 279 true 144 11430264204999448096243011399086623239962679))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 476395313689313848848724450404475496038519))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 889419703056066493565685156762715285880847))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 273 true 141 1806370566419999647787438803057395181289551))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 448636696409170331795891492912559814606895))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 272 true 141 1554968127853076565767314805713634934653039))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1548839284817893084543843570539917492617247))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 271 true 141 1397997700751853083903793540424483012083807))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 588632939602491789403562525524649456959551))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024914 0 data=true.
Proof. vm_compute;reflexivity. Qed.
