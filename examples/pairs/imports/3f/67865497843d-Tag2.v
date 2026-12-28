(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 273 538 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 522038098402743819910230646239257721569344))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 536922614187363275573519976634377278849056))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 666402771095263138219350609127538318901344))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 684393957000082203314624014136021285339152))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1437234502485113711593728343385588038107216))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 451272557281814605005332775740105799237680))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1030566415867994695252796459520074513907824))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 771272052510135666524818699367181527564296))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 483237345354194068668207766196248308088904))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 623120211750328451989937762585882545618984))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 1038044735649030368510995334529153000013928))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 745672908921524871012443962665956381032472))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 1118173796202855800715742910952958110728280))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 1067484707117604779247841950700063705530424))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 680564733841876926926749214863536422912120))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 782836220185337248265198791242572679513092))
    (finish (stop 137 139 false 139 0)))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 268 269 true 139 496637366141755110609827372548688764207172))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 626419192736982901425533326329915688091684))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 555183896027016074276810282138087702134884))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1777153715466827481895705326640844461047828))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 771043208852234664057936962234451775979604))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 773684482222780677201365979671772658663476))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 274 271 true 142 3194911143020691233457624189176871737360500))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 276 true 143 5658762347458349087005804125007765754347532))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 687518210464454486797244869337609943384140))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 485393340102632241559809433727049394028588))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 589487360798690276231253258900187492909164))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 797512434468037404077398713043603641335836))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 554004429510369107248151191455272806645852))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 612321479711181865497809254401444325359676))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 276 274 true 143 6010747729291457018617049065674753687158908))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 267 530 false 139 0)) (fork
    (finish (stop 274 541 true 141 1742245718635204932932477990050653242654978))
    (finish (stop 272 537 true 140 1045347431181122959759486794030391945593090))))
    (finish (stop 267 528 false 139 0)))
    (finish (stop 266 526 false 139 0)))
    (finish (stop 265 521 false 139 0)))
    (finish (stop 264 519 false 139 0)))
    (finish (stop 263 516 false 139 0)))
    (finish (stop 262 514 false 139 0)))
    (finish (stop 261 510 false 139 0)))
    (finish (stop 260 508 false 139 0)))
    (finish (stop 259 505 false 139 0)))
    (finish (stop 258 503 false 139 0)))
    (finish (stop 257 374 false 139 0)))
    (finish (stop 256 373 false 139 0)))
    (finish (stop 255 371 false 139 0)))
    (finish (stop 254 370 false 139 0)))
    (finish (stop 253 367 false 139 0)))
    (finish (stop 252 366 false 139 0)))
    (finish (stop 251 364 false 139 0)))
    (finish (stop 250 363 false 139 0)))
    (finish (stop 249 359 false 139 0)))
    (finish (stop 248 358 false 139 0)))
    (finish (stop 247 356 false 139 0)))
    (finish (stop 246 355 false 139 0)))
    (finish (stop 245 352 false 139 0)))
    (finish (stop 244 351 false 139 0)))
    (finish (stop 243 349 false 139 0)))
    (finish (stop 242 348 false 139 0)))
    (finish (stop 241 343 false 139 0)))
    (finish (stop 240 342 false 139 0)))
    (finish (stop 239 340 false 139 0)))
    (finish (stop 238 339 false 139 0)))
    (finish (stop 237 336 false 139 0)))
    (finish (stop 236 335 false 139 0)))
    (finish (stop 235 333 false 139 0)))
    (finish (stop 234 332 false 139 0)))
    (finish (stop 233 328 false 139 0)))
    (finish (stop 232 327 false 139 0)))
    (finish (stop 231 325 false 139 0)))
    (finish (stop 230 324 false 139 0)))
    (finish (stop 229 321 false 139 0)))
    (finish (stop 228 320 false 139 0)))
    (finish (stop 227 318 false 139 0)))
    (finish (stop 226 317 false 139 0)))
    (finish (stop 225 311 false 139 0)))
    (finish (stop 224 310 false 139 0)))
    (finish (stop 223 308 false 139 0)))
    (finish (stop 222 307 false 139 0)))
    (finish (stop 221 304 false 139 0)))
    (finish (stop 220 303 false 139 0)))
    (finish (stop 219 301 false 139 0)))
    (finish (stop 218 300 false 139 0)))
    (finish (stop 217 296 false 139 0)))
    (finish (stop 216 295 false 139 0)))
    (finish (stop 215 293 false 139 0)))
    (finish (stop 214 292 false 139 0)))
    (finish (stop 213 289 false 139 0)))
    (finish (stop 212 288 false 139 0)))
    (finish (stop 211 286 false 139 0)))
    (finish (stop 210 285 false 139 0)))
    (finish (stop 209 280 false 139 0)))
    (finish (stop 208 279 false 139 0)))
    (finish (stop 207 277 false 139 0)))
    (finish (stop 206 276 false 139 0)))
    (finish (stop 205 273 false 139 0)))
    (finish (stop 204 272 false 139 0)))
    (finish (stop 203 270 false 139 0)))
    (finish (stop 202 269 false 139 0)))
    (finish (stop 201 265 false 139 0)))
    (finish (stop 200 264 false 139 0)))
    (finish (stop 199 262 false 139 0)))
    (finish (stop 198 261 false 139 0)))
    (finish (stop 197 258 false 139 0)))
    (finish (stop 196 257 false 139 0)))
    (finish (stop 195 255 false 139 0)))
    (finish (stop 194 254 false 139 0)))
    (finish (stop 193 247 false 139 0)))
    (finish (stop 192 246 false 139 0)))
    (finish (stop 191 244 false 139 0)))
    (finish (stop 190 243 false 139 0)))
    (finish (stop 189 240 false 139 0)))
    (finish (stop 188 239 false 139 0)))
    (finish (stop 187 237 false 139 0)))
    (finish (stop 186 236 false 139 0)))
    (finish (stop 185 232 false 139 0)))
    (finish (stop 184 231 false 139 0)))
    (finish (stop 183 229 false 139 0)))
    (finish (stop 182 228 false 139 0)))
    (finish (stop 181 225 false 139 0)))
    (finish (stop 180 224 false 139 0)))
    (finish (stop 179 222 false 139 0)))
    (finish (stop 178 221 false 139 0)))
    (finish (stop 177 216 false 139 0)))
    (finish (stop 176 215 false 139 0)))
    (finish (stop 175 213 false 139 0)))
    (finish (stop 174 212 false 139 0)))
    (finish (stop 173 209 false 139 0)))
    (finish (stop 172 208 false 139 0)))
    (finish (stop 171 206 false 139 0)))
    (finish (stop 170 205 false 139 0)))
    (finish (stop 169 201 false 139 0)))
    (finish (stop 168 200 false 139 0)))
    (finish (stop 167 198 false 139 0)))
    (finish (stop 166 197 false 139 0)))
    (finish (stop 165 194 false 139 0)))
    (finish (stop 164 193 false 139 0)))
    (finish (stop 163 191 false 139 0)))
    (finish (stop 162 190 false 139 0)))
    (finish (stop 161 184 false 139 0)))
    (finish (stop 160 183 false 139 0)))
    (finish (stop 159 181 false 139 0)))
    (finish (stop 158 180 false 139 0)))
    (finish (stop 157 177 false 139 0)))
    (finish (stop 156 176 false 139 0)))
    (finish (stop 155 174 false 139 0)))
    (finish (stop 154 173 false 139 0)))
    (finish (stop 153 169 false 139 0)))
    (finish (stop 152 168 false 139 0)))
    (finish (stop 151 166 false 139 0)))
    (finish (stop 150 165 false 139 0)))
    (finish (stop 149 162 false 139 0)))
    (finish (stop 148 161 false 139 0)))
    (finish (stop 147 159 false 139 0)))
    (finish (stop 146 158 false 139 0)))
    (finish (stop 145 153 false 139 0)))
    (finish (stop 144 152 false 139 0)))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 142 149 false 139 0)))
    (finish (stop 141 146 false 139 0)))
    (finish (stop 140 145 false 139 0)))
    (finish (stop 139 143 false 139 0))))
    (finish (stop 269 270 true 139 130))) (fork
    (finish (stop 271 271 true 140 1065758411590747993031203751166897916215362))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 281 279 true 145 22508833972146203814528699769200572450734114))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 269 268 true 139 671767250034442392925297532028687703081058))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 907961000806451524729318913893311677726738))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 1100787040248730470247850552371497349939282))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 142 3103270117843112115541805328708018800427058))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 533307539556840806862973853497438729404530))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 838263642664434177364541650193503195037706))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 271 271 true 140 1138278120938715842895343190511793039474762))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 484861169782509196576961621757752357421098))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 269 268 true 139 576893257845627144564457912955796298137706))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 275 273 true 142 2924923767286678555335860250375996265463834))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 964820006080493225302875492512700009807962))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1503619570616263720564877888760090518880314))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 283 282 true 146 44710380754475946591379716419674888839626874))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 559905925637913776575795434815491701542918))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 273 272 true 141 1654672755823874354992324928711047805665350))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 460958534308105286872023364933233391173670))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 849440513019546352886742608380018957484134))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 665033398539992200563312844226572104761366))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 270 true 141 1520955817967174845253108721251540893958230))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 2956107805982831735670421560111045449613366))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 823483327948671081581366549984879071723638))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 465599588080232697113928125225200444768270))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 283 281 true 146 44795146639185198756335952579871721054535758))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 464397177900125947452952102527816844705838))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 607281735978262945021816524016160465748078))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 281 277 true 145 22505554448251840970998916279177070967259166))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 3016729318167018565780508924184693871476830))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 524704766234110056958210525669878568845374))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1742245718635204932932477990050653242654846))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 138 141 false 139 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 284 true 139 457339501141741294894775472388296476196993))
    (finish (stop 273 289 true 140 891093163984791061391943009127182008049793)))
    (finish (stop 144 155 false 139 0)))
    (finish (stop 143 153 false 139 0)))
    (finish (stop 142 150 false 139 0)))
    (finish (stop 141 148 false 139 0)))
    (finish (stop 140 144 false 139 0)))) (fork
    (finish (stop 270 271 true 139 694726626023001899691817932003186636226625))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 655195309523546940792500207260894989647905))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 270 true 139 635319129761649136508760908578724991991905))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 275 280 true 142 3096016490037829465024041130093042592645137))
    (finish (stop 139 140 false 139 0)))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 277 true 142 3182220091956312919017400650305920120651857))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1043786093735433024159100605353521684938801))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 269 true 139 622248843210801097750713391514917145673841))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 274 true 139 651857878570050384725038755129708007686153))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 272 true 139 137))) (fork
    (finish (stop 272 272 true 140 1025355181758244053131757448794147121004617))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 505819422308691279021118498414753644281897))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 274 true 141 1652593444156999185167219028231807377080425))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 269 true 139 618692360664042343421471340382032161144857))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 269 true 139 659203222129899194007899577412745150070873))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 705180961061899538124076781962156245516345))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 274 true 142 3016262900387198540139352520275193426346105))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 722263666544353668873446424873472293701637))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 270 271 true 139 487298248650958763742942644686175718080581))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 896887480380053098843241869374844649340965))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 931796478490795507241493203208110818197605))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 274 272 true 141 1682513076093892826273227505293475855728661))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 269 true 139 612483256705450461702209957505813559902293))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 631356247496115735720462488743253588836405))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 276 273 true 142 3221112885273603495144304033949117889642613))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 979330134005900402411175565684010811654157))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 274 true 141 1771943339222467896897369232325821023125581))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 280 278 true 144 11465863906338115273586711889519445704441901))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 1097434559423950673155095377494537528148077))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 278 276 true 143 5699163261680265301938895227776210147737629))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 269 true 139 590004968662507031799235868863002170097757))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 693824152217947896967766292572911223963709))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 871122859317602466466238995025326621327485))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 484857919919202415933518213898683398832643))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 131))) (fork
    (finish (stop 274 273 true 141 1446249623371666947391069289076441636405315))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 694176314802864870570368066920594276352035))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 738717962793117006290252249088402057592931))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 690313120136056093104298075818261523464211))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 678278105097547306417910135451761994891347))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 902460765443078425388947369897120478789683))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 927779873409938720632890867162716028534899))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 672521935297707163224891220678944234799115))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 274 273 true 141 1535919723240902032489787623499674765230155))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 656645029921439146249625047422782098374699))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 272 true 141 1421716344345628211798390407438181091770475))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 658657988733239489633597320513664415957019))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1596417622961265723972251457646089113436251))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 540146879011591732846874493418101268283451))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 280 277 true 144 11368153314094712187384418885080512408322171))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 283 286 true 146 44668926662668023007871517896854659987283975))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 270 269 true 139 503926628059463575263881645992408487297095))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 1122394109106622669414103169598430342283303))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 500466345003357758669760520703062889726055))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 1031262655371943661026751921410895666741271))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 545692716721581566369209659617966500610135))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1081900181880695214707603747209764698849335))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 688731510647979450049870205441898859987063))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 281 283 true 145 22427808616870763937071437360579275307089935))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 517619541381935567611615224705474856222799))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 142 2861442939076848666453331811058348300697647))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 449948993485177162641430305133137760354415))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 698062544442916350785755812269330014404639))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 606420212397233672037434134383213146013791))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 647536784006870165303430406313284827349055))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024896 0 data=true.
Proof. vm_compute;reflexivity. Qed.
