(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 150 150 147 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 718241626556274938940191917271155040321600))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 271 266 true 142 3068610178446520171677236138051083614289952))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 504936491697992150278460640289162704978016))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 141 1400978060393169604548109558812380313419792))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 903525601724526717136709845927256106467408))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 1073548809499700819314399673102953219096624))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1094496965553266009075977963891317966635120))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 546970600652090309387277067874420513257480))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 273 272 true 142 2829263022100004428062114161530944358449224))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 905467321931116623569445487747642421149736))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 1017315030440203356826160695106360005623912))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 661496740962078808852753946008190919376920))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 677869463202366260125624720932536819122264))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 1035883059215052222851975485711288497078328))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 273 270 true 142 2882872212554190662461709674161940287455352))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork (fork
    (finish (stop 280 285 true 145 22649194342257664128122213870658492154511492))
    (finish (stop 273 277 true 141 1412578213880839144503277921398176444781188)))
    (finish (stop 138 141 false 139 0)))) (fork
    (finish (stop 274 273 true 142 3005881867871806265385893061618355790676036))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1490627093632626208133937776650490247905316))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 669428616164022443154683068094773490352228))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 275 272 true 143 5669486496293602406184853539017533513793556))
    (finish (stop 137 136 false 139 0)))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 568077029727572213820099332132492852330580))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 688725454315039964937688368899963458945076))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 274 271 true 142 2979682545943197655317039749976278343614580))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 1039508720596697397063923436275027045253132))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 895850943164886001789128729340240340189260))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 615485165933068319987529103624140295766060))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 1065425420057454114019698799675926550413420))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 690408871665568898956650523930011734376476))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1587547116952301426962193374180984760565852))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 463510792798923555796430270934734405107772))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 958235145249362713112862894527859283460220))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 130))) (fork
    (finish (stop 268 268 true 139 683957768512157549583422643907507920044098))
    (finish (stop 137 136 false 139 0)))) (fork (fork (fork (fork
    (finish (stop 273 277 true 140 1001685078649082568277884655952025532497954))
    (finish (stop 276 282 true 141 1516987838072775954412517461718547153748514)))
    (finish (stop 141 144 false 139 0)))
    (finish (stop 140 142 false 139 0))) (fork
    (finish (stop 270 271 true 139 646451296263853552106215107031359398346850))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 473988993113791790896865799173959598473234))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 479479525548799445068837328078338059665490))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1469788134935393372088537551913912484495410))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1648285250069160799708653676573556245266546))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 851698084215773623261312191708596859633674))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 275 275 true 142 2837122932695508880238419550497771612012618))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 488077535489513114257237893606088191770666))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 1111633705181924090738422070464217238995050))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 620129097151392548903694253600970956079130))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1500840513393544998278026001661277648191578))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1629880851416906929025548314401856531988538))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 1110681645629943144744454718657291442192506))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 963165322284408910852638747801883397731846))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 271 271 true 140 872769292335843353831873027131341856047174))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 531290961344323172940555328673187341795366))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 577963852342591582138356987463421860511846))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 940902398684420766983274310471883228708886))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 672793351193744005837966442693750360637526))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1673644866917920478634207141805606723125302))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 745218383556855234984790390275572383088758))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 826258187987682006900400830190522704330766))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 585164407954963219146584933228443709997134))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 819701901116495974349661047062233610190894))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1659870801280422126456883258910959728590958))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 723014555962195209731291135182061394984990))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 800151098413423290557758872035350762487902))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1007715566130283994234514958776528780918846))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 283 279 true 146 44949939540788287269657932143306853660491902))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 129))) (fork
    (finish (stop 270 269 true 140 1107696992931902554033067556747586387836993))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1068602809976292371605551333607550209753121))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 1031895981687593969547922847845772278366305))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 272 274 true 139 605594035277950587363749426130361650774033))
    (finish (stop 142 145 false 139 0))) (fork (fork (fork (fork (fork (fork
    (finish (stop 273 292 true 139 145))
    (finish (stop 276 293 true 140 891093163984791061391943009127182008049809)))
    (finish (stop 147 163 false 139 0)))
    (finish (stop 146 160 false 139 0)))
    (finish (stop 145 158 false 139 0)))
    (finish (stop 144 147 false 139 0)))
    (finish (stop 143 146 false 139 0)))) (fork
    (finish (stop 272 272 true 139 517405708082757438098413533841756331704401))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 273 276 true 140 726816715324743491543430804340693956296753))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 273 276 true 140 957862961410542936668449828550980786978929))
    (finish (stop 140 140 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 281 true 143 5954584592811951000986761143186430453579785))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 272 true 139 137))) (fork
    (finish (stop 272 272 true 140 978744265491979155044854994698203157233737))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 507377488341173206257517113294789959221289))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 842518371308809496224801406015741211181161))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 717315262747133169575362543014133415018521))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 274 true 142 3047301768664160552452754966094849989673049))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 485662392066699872402599506232321985478713))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1012680323956712867267002831716942197293177))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 138 141 false 139 0)) (fork
    (finish (stop 140 143 false 139 0))
    (finish (stop 276 280 true 142 3232767348533529529970482170360482109032197))))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 274 274 true 141 1583079854547641367102930571432710258032709))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 513617559721883732931730312646042119569445))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 670518992013943683788139936660789298987109))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 269 true 139 582792462858177295445934477861279659720725))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 286 286 true 147 89373781000675622028154933005272463068627029))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 683107032673696530843375732434660254285877))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 276 273 true 142 2962838568780611201375602706908405817147509))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 829401113880995889387974403658189922369549))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 274 true 141 1427918961640196838582727471750338102427725))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 448068797082199227893167666528465429987373))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 273 true 141 1431863006251452367114201618632831102091373))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 1136435431939147562268365677994440017313821))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 269 true 139 644635770197697760919748773988496589193309))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 550982619459625638220350941077351289585725))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 871122859317602466466238995025326621327485))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0))
    (finish (stop 269 270 true 139 131))) (fork (fork
    (finish (stop 273 276 true 140 792421526365961651511589068903008918569027))
    (finish (stop 274 276 true 140 1091356486229796467471966360297010332440899)))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1460372427652514901763470564607749368315939))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 475590819863089569972813388869538175516771))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 279 283 true 144 11219296035708599928726380447952795984723987))
    (finish (stop 139 140 false 139 0)))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 581144737418665433011382181501337281232979))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 567845164317965506892351054047772997058611))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1664406127202040259415231048600636264284275))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 767918697197529021587499064729772463095819))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 284 284 true 146 44981776232478968303679441306064114837094475))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 575532222677075054193804278501597784309803))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 486705470638619548816902829867539988742251))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 613504943904343406001723888401229996359707))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 274 true 142 2965551963745215649202913502160498563481691))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 609766383617518529819515364576467770933307))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1524465003805804316315918241294321587323003))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 1101513431602169961020460197150669117758471))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 270 269 true 139 478000211129032531967327694313345173684295))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 753816437842222516112052645038522594492455))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 1097192151852813116192429802742911558746215))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 139 657003864286878119907930035250707570884631))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 893951414737907671921460083108991897436247))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 679746211003527981532735586670711891034167))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 570313246959492864764615842055643522400375))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 270 266 true 139 633933927243826827635387843030794322837519))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 659903784226115551860380804954032086974543))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 142 2934219827870557863955029568612260126916655))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 272 true 141 1652485610535841133867029706884042134126703))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 139 446898444726678214787372758988516570955807))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 656415067625799659579479501071713145192543))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 649621301970575970058904226949004655591487))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024904 0 data=true.
Proof. vm_compute;reflexivity. Qed.
