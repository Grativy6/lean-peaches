(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 148 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 270 266 true 142 2812414131066784264018923886840115001032768))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1569496854830491232370623537579742671667232))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 449852180027323521025242449589097256190048))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 900173964147515027930863633199319273701392))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1684805416662368573276540214731281694457936))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 561284414727999356849113699397915402829872))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 705346860595290898461167793695403167187056))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 572743215061122666167853165536945504450568))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 271 269 true 141 1561527510252753005479267940025985751056456))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 143 5845361658263067164796162421382850210168872))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 446722655986189376797890310629050269302888))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 596057764062271992887067200161006133182488))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 1048529569307452987367624258273648100507736))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 807958572750633488808361920087334160695352))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 694856593252556342392210948375670687793272))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 269 270 true 139 491632983830994976409821829421421249429572)) (fork (fork (fork (fork
    (finish (stop 142 147 false 139 0))
    (finish (stop 280 289 true 144 11559543475140386620518971631976262656559300)))
    (finish (stop 141 145 false 139 0)))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 139 140 false 139 0))))) (fork (fork
    (finish (stop 268 268 true 139 447243136784775927524620651785418765762596))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 271 true 141 1402174378665783810225715752966477297221732))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 508944471581633111213929749397132724404244))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 1000785546208404111308466609958518727376980))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 621637372113948749264853344706018855092276))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 578628897301123298465502059024757358067828))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 275 true 142 2842964816284833572902186567560742498746380))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 814548828585888455589087802310537041150028))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 806274674802212706195780088311462995427372))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 485356387299647595763147522189296706519148))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 520174457452454621026012788595946493575196))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 280 277 true 145 22538497316712286580821263684319020956254300))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 142 3114677063503353054843118733466026846978108))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 528118233461296495295157390734104264179836))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 266 265 true 139 474766691659841116981435060579622939787330))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 552337214727753076154125807832106799202338))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 267 265 true 139 522608065649415656982128527943811406495842))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 269 true 141 1799647318044455856674415335785322584735762))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1066548511699964423775695609784124494053458))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 142 2942494164841640105462065212353883788017714))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 523263892820689982527312687349960445788274))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 140 146 false 139 0)) (fork (fork (fork
    (finish (stop 144 152 false 139 0))
    (finish (stop 274 287 true 140 1052867532068214263487504614210581977966858)))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 142 149 false 139 0))))
    (finish (stop 272 276 true 139 138))) (fork
    (finish (stop 275 279 true 140 948314803428225907015034387884034431647818)) (fork (fork
    (finish (stop 144 150 false 139 0))
    (finish (stop 276 284 true 140 721283581909264590966979980313466943546058)))
    (finish (stop 143 148 false 139 0))))) (fork (fork
    (finish (stop 271 272 true 139 511375510227011767009120653765965812596778))
    (finish (stop 140 142 false 139 0))) (fork
    (finish (stop 279 279 true 143 5695826837818962554952643027059522104459370))
    (finish (stop 140 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 271 true 140 722483730729993121947845147746313080668186))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 750319028559899462710986155403877499797594))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 973946578756212139772310019580448399687738))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 576098047197148818643493210381983581995130))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 281 true 139 544451787073501541541399371890829138329734))
    (finish (stop 270 284 true 139 460135929427086516997161171783555323027590)))
    (finish (stop 143 154 false 139 0)))
    (finish (stop 142 152 false 139 0)))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 140 145 false 139 0)))
    (finish (stop 139 142 false 139 0)))) (fork
    (finish (stop 269 268 true 139 524705263472638138034522792362256277438534))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 465741305933354591025314635513929249325094))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 446090959203268707718042929746701228965990))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 572718603226837227392630124467110547554326))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1076345920530043610611057146103999674450006))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 139 634453307114446835414686913878642672009270))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 998601141025359038341205707334452787544182))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1776753615176428141698833712844705643134990))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 640337252646929691378117892495873979449422))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 281 278 true 145 22529912197874032002832354339783273367994414))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 287 285 true 148 178695370578236746983659957493976433166385262))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 723615234722022056629757701596724143849502))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 506953057908171262984212013549431780540510))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 969254970575547903499051740125000869347390))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 577118894297911634033883334204278886629502))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 270 267 true 141 1647926056540844680307505914918611852460097))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 786344750272938637371377096452635403223073))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 275 273 true 143 5857909865538757767033851200872892944351329))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork
    (finish (stop 272 268 true 141 1740890937399957311020213950629901197377553))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 815710952079195691792277318171499792695377))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 274 273 true 142 3030251178958411223453096239312515729719345))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1650289725886804452844992617620459004887153))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 277 true 142 2830913754141405061689634317565106381998089))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 269 270 true 139 577056021582026751025864606043859736068169))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 795670047591771040478793207428886575448105))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 269 true 139 693723561385868023516078794649686253764713))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 277 275 true 143 5830549080878054385602772814665108066140185))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 523795516795017249798383462778340338827353))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 279 276 true 144 11400641995304205656649572166018732100943929))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 560104775951864710860714603832690476056697))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 274 274 true 141 1559290151887534437629264850986497107558469))
    (finish (stop 139 140 false 139 0)))) (fork (fork (fork
    (finish (stop 279 284 true 142 3076599044080514670698500096778905606684709))
    (finish (stop 280 284 true 142 2815993520510388038234265620876791119593253)))
    (finish (stop 142 145 false 139 0))) (fork
    (finish (stop 272 273 true 139 546284897867089241104213244656873415639141))
    (finish (stop 141 144 false 139 0))))) (fork (fork (fork
    (finish (stop 275 274 true 141 1742964698781669875657486609563123194003477))
    (finish (stop 140 139 false 139 0))) (fork
    (finish (stop 271 271 true 139 520091568539176729556319922403115882512469))
    (finish (stop 140 139 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 942563918837728311130979654709327895199797))
    (finish (stop 140 139 false 139 0))) (fork
    (finish (stop 273 273 true 140 915838089095807036430723064533157412864117))
    (finish (stop 140 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 277 true 139 696661488282470606978040971719499138019341))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 272 275 true 139 141))) (fork
    (finish (stop 272 274 true 139 622525113042771892464151472714479621374029))
    (finish (stop 141 145 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 649349656492048422783760569498838985867309))
    (finish (stop 141 144 false 139 0))) (fork
    (finish (stop 274 275 true 140 809509091721421958591597283994195858554989))
    (finish (stop 141 144 false 139 0))))) (fork (fork (fork
    (finish (stop 273 275 true 139 478539344038135378903040106500393717989405))
    (finish (stop 142 144 false 139 0))) (fork
    (finish (stop 275 276 true 140 867820564723734674387218564514859500699741))
    (finish (stop 142 144 false 139 0)))) (fork (fork
    (finish (stop 274 276 true 139 531491458025568894997440572924366577205309))
    (finish (stop 143 146 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 275 290 true 139 547288359616506552014176096157467393654909))
    (finish (stop 278 293 true 140 891093163984791061391943009127182008049789)))
    (finish (stop 149 163 false 139 0)))
    (finish (stop 148 158 false 139 0)))
    (finish (stop 147 156 false 139 0)))
    (finish (stop 146 153 false 139 0)))
    (finish (stop 145 151 false 139 0)))
    (finish (stop 144 147 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 269 269 true 139 622164826362155315334764551688377000263747))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 716229013268024419612470837721212920004643))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 276 278 true 141 1822372700471490749482316633552104816902243)) (fork (fork
    (finish (stop 143 147 false 139 0))
    (finish (stop 273 278 true 139 653473054202848994475857651426444241084131)))
    (finish (stop 142 144 false 139 0)))))) (fork (fork (fork
    (finish (stop 270 268 true 139 587983302870374998268845085433239896588307))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1039911680239850840949516174318480354443347))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1062462219644809394333328830052685360136243))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 522003784680685882279799878256814679130227))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 660734923014335422386543880898226568241163))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 280 279 true 144 11522440570255213305927642961086487415750731))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 865083495567404157494619737296295499399211))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 272 true 141 1782637011281496039841027003435362707046507))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1630578962709461694023810082637868001394715))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 550637954829061419230817749990941873143899))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1480267730015579269762076011434169327419451))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 612508260457689234234074293377182780620923))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 139 661367763888519501488546991430746457070599))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 272 272 true 140 722622508501918702264553488537957733236807))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 278 275 true 143 5676388485222279905108405926781141745926183))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 274 true 142 3072851765583266524693379929648261819793511))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1495582715969796119213761663635527846330391))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 1042595061091931895439438328075794918670423))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 520506462241978416854300356603906107637815))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 595153859744721372597442188398162601836663))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1796096027248867055142290639826057080340495))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 272 true 140 985021714521136212898238882359518490001487))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1520794207399087988627505237605968515170351))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 272 true 141 1414482020978568807160111437512605316415599))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 139 459562510071826078556973779944955071954975))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 491189417241359349778339358076047793848415))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 667248845574835516578049435141611905351743))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024894 0 data=true.
Proof. vm_compute;reflexivity. Qed.
