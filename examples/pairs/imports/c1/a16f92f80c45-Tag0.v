(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 268 532 140 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 126 120 false 133 0)) (fork
    (finish (stop 252 248 true 133 10253418553652370861315236661878331539520))
    (finish (stop 127 121 false 133 0)))) (fork (fork
    (finish (stop 255 250 true 134 14248898596801795693776579619181306052640))
    (finish (stop 128 127 false 133 0))) (fork
    (finish (stop 255 250 true 134 13060626607061288369671362858543352905824))
    (finish (stop 128 127 false 133 0))))) (fork (fork (fork
    (finish (stop 258 256 true 135 31051812511880353464944767867026319343632))
    (finish (stop 129 127 false 133 0))) (fork
    (finish (stop 254 251 true 133 10770820352539672755261989031615695683664))
    (finish (stop 129 127 false 133 0)))) (fork (fork
    (finish (stop 256 255 true 134 15711127623013371772213278227442488574000))
    (finish (stop 129 127 false 133 0))) (fork
    (finish (stop 258 256 true 135 28775127652751858816621615240948899381360))
    (finish (stop 129 127 false 133 0)))))) (fork (fork (fork (fork
    (finish (stop 259 256 true 135 30817622090173570028515553595653899436040))
    (finish (stop 130 128 false 133 0))) (fork
    (finish (stop 261 258 true 136 47675915695392835435088268683584997425224))
    (finish (stop 130 128 false 133 0)))) (fork (fork
    (finish (stop 257 255 true 134 13334210228006725463570466068153910689832))
    (finish (stop 130 128 false 133 0))) (fork
    (finish (stop 257 255 true 134 14475375950847470413164515374394219954280))
    (finish (stop 130 128 false 133 0))))) (fork (fork (fork
    (finish (stop 261 258 true 136 48774621467442897839452766645695083970584))
    (finish (stop 130 128 false 133 0))) (fork
    (finish (stop 259 256 true 135 29270222055852717632944167171299834069080))
    (finish (stop 130 128 false 133 0)))) (fork (fork
    (finish (stop 259 256 true 135 22137275936481819488355156669671759937592))
    (finish (stop 130 128 false 133 0))) (fork
    (finish (stop 259 256 true 135 27222589353675077077069968594541456916600))
    (finish (stop 130 128 false 133 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 258 256 true 134 20603718282435090107239670595411885851652))
    (finish (stop 131 128 false 133 0))) (fork
    (finish (stop 258 256 true 134 17519793517073754053395925284759122477124))
    (finish (stop 131 128 false 133 0)))) (fork (fork
    (finish (stop 258 256 true 134 16633191214661174899166029812187053162532))
    (finish (stop 131 128 false 133 0))) (fork
    (finish (stop 256 255 true 133 10732108953514532735410910247258563805284))
    (finish (stop 131 128 false 133 0))))) (fork (fork (fork
    (finish (stop 258 256 true 134 13129925348682487301571361714558052859924))
    (finish (stop 131 128 false 133 0))) (fork
    (finish (stop 260 260 true 135 30588778432272567561633816462924147851348))
    (finish (stop 131 128 false 133 0)))) (fork (fork
    (finish (stop 258 256 true 134 11451980319878519043406859024611865002036))
    (finish (stop 131 128 false 133 0))) (fork
    (finish (stop 258 256 true 134 15312706511442230855851857334429569515636))
    (finish (stop 131 128 false 133 0)))))) (fork (fork (fork (fork
    (finish (stop 258 256 true 134 18241833376873116636906632218775881252876))
    (finish (stop 131 128 false 133 0))) (fork
    (finish (stop 258 256 true 134 12397994493312575285909648192981811855436))
    (finish (stop 131 128 false 133 0)))) (fork (fork
    (finish (stop 262 260 true 136 49831910443831008326689936214386083364908))
    (finish (stop 131 128 false 133 0))) (fork
    (finish (stop 260 259 true 135 23257502242248673028197912133725189046380))
    (finish (stop 131 128 false 133 0))))) (fork (fork (fork
    (finish (stop 258 256 true 134 13501861082195184257783617520809682141212))
    (finish (stop 131 128 false 133 0))) (fork
    (finish (stop 260 259 true 135 31330713919807627368407794440076833849436))
    (finish (stop 131 128 false 133 0)))) (fork (fork
    (finish (stop 264 262 true 137 89647764120620385618065857386248352563260))
    (finish (stop 131 128 false 133 0))) (fork
    (finish (stop 256 255 true 133 124))
    (finish (stop 131 128 false 133 0)))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 135 false 133 0)) (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 267 530 false 139 0))
    (finish (stop 268 531 false 139 0)))
    (finish (stop 266 528 false 138 0)))
    (finish (stop 264 523 false 137 0)))
    (finish (stop 262 520 false 136 0)))
    (finish (stop 260 516 false 135 0)))
    (finish (stop 258 513 false 134 0)))
    (finish (stop 256 379 false 133 0)))
    (finish (stop 255 377 false 133 0)))
    (finish (stop 254 376 false 133 0)))
    (finish (stop 253 373 false 133 0)))
    (finish (stop 252 372 false 133 0)))
    (finish (stop 251 370 false 133 0)))
    (finish (stop 250 369 false 133 0)))
    (finish (stop 249 365 false 133 0)))
    (finish (stop 248 364 false 133 0)))
    (finish (stop 247 362 false 133 0)))
    (finish (stop 246 361 false 133 0)))
    (finish (stop 245 358 false 133 0)))
    (finish (stop 244 357 false 133 0)))
    (finish (stop 243 355 false 133 0)))
    (finish (stop 242 354 false 133 0)))
    (finish (stop 241 349 false 133 0)))
    (finish (stop 240 348 false 133 0)))
    (finish (stop 239 346 false 133 0)))
    (finish (stop 238 345 false 133 0)))
    (finish (stop 237 342 false 133 0)))
    (finish (stop 236 341 false 133 0)))
    (finish (stop 235 339 false 133 0)))
    (finish (stop 234 338 false 133 0)))
    (finish (stop 233 334 false 133 0)))
    (finish (stop 232 333 false 133 0)))
    (finish (stop 231 331 false 133 0)))
    (finish (stop 230 330 false 133 0)))
    (finish (stop 229 327 false 133 0)))
    (finish (stop 228 326 false 133 0)))
    (finish (stop 227 324 false 133 0)))
    (finish (stop 226 323 false 133 0)))
    (finish (stop 225 317 false 133 0)))
    (finish (stop 224 316 false 133 0)))
    (finish (stop 223 314 false 133 0)))
    (finish (stop 222 313 false 133 0)))
    (finish (stop 221 310 false 133 0)))
    (finish (stop 220 309 false 133 0)))
    (finish (stop 219 307 false 133 0)))
    (finish (stop 218 306 false 133 0)))
    (finish (stop 217 302 false 133 0)))
    (finish (stop 216 301 false 133 0)))
    (finish (stop 215 299 false 133 0)))
    (finish (stop 214 298 false 133 0)))
    (finish (stop 213 295 false 133 0)))
    (finish (stop 212 294 false 133 0)))
    (finish (stop 211 292 false 133 0)))
    (finish (stop 210 291 false 133 0)))
    (finish (stop 209 286 false 133 0)))
    (finish (stop 208 285 false 133 0)))
    (finish (stop 207 283 false 133 0)))
    (finish (stop 206 282 false 133 0)))
    (finish (stop 205 279 false 133 0)))
    (finish (stop 204 278 false 133 0)))
    (finish (stop 203 276 false 133 0)))
    (finish (stop 202 275 false 133 0)))
    (finish (stop 201 271 false 133 0)))
    (finish (stop 200 270 false 133 0)))
    (finish (stop 199 268 false 133 0)))
    (finish (stop 198 267 false 133 0)))
    (finish (stop 197 264 false 133 0)))
    (finish (stop 196 263 false 133 0)))
    (finish (stop 195 261 false 133 0)))
    (finish (stop 194 260 false 133 0)))
    (finish (stop 193 253 false 133 0)))
    (finish (stop 192 252 false 133 0)))
    (finish (stop 191 250 false 133 0)))
    (finish (stop 190 249 false 133 0)))
    (finish (stop 189 246 false 133 0)))
    (finish (stop 188 245 false 133 0)))
    (finish (stop 187 243 false 133 0)))
    (finish (stop 186 242 false 133 0)))
    (finish (stop 185 238 false 133 0)))
    (finish (stop 184 237 false 133 0)))
    (finish (stop 183 235 false 133 0)))
    (finish (stop 182 234 false 133 0)))
    (finish (stop 181 231 false 133 0)))
    (finish (stop 180 230 false 133 0)))
    (finish (stop 179 228 false 133 0)))
    (finish (stop 178 227 false 133 0)))
    (finish (stop 177 222 false 133 0)))
    (finish (stop 176 221 false 133 0)))
    (finish (stop 175 219 false 133 0)))
    (finish (stop 174 218 false 133 0)))
    (finish (stop 173 215 false 133 0)))
    (finish (stop 172 214 false 133 0)))
    (finish (stop 171 212 false 133 0)))
    (finish (stop 170 211 false 133 0)))
    (finish (stop 169 207 false 133 0)))
    (finish (stop 168 206 false 133 0)))
    (finish (stop 167 204 false 133 0)))
    (finish (stop 166 203 false 133 0)))
    (finish (stop 165 200 false 133 0)))
    (finish (stop 164 199 false 133 0)))
    (finish (stop 163 197 false 133 0)))
    (finish (stop 162 196 false 133 0)))
    (finish (stop 161 190 false 133 0)))
    (finish (stop 160 189 false 133 0)))
    (finish (stop 159 187 false 133 0)))
    (finish (stop 158 186 false 133 0)))
    (finish (stop 157 183 false 133 0)))
    (finish (stop 156 182 false 133 0)))
    (finish (stop 155 180 false 133 0)))
    (finish (stop 154 179 false 133 0)))
    (finish (stop 153 175 false 133 0)))
    (finish (stop 152 174 false 133 0)))
    (finish (stop 151 172 false 133 0)))
    (finish (stop 150 171 false 133 0)))
    (finish (stop 149 168 false 133 0)))
    (finish (stop 148 167 false 133 0)))
    (finish (stop 147 165 false 133 0)))
    (finish (stop 146 164 false 133 0)))
    (finish (stop 145 159 false 133 0)))
    (finish (stop 144 158 false 133 0)))
    (finish (stop 143 156 false 133 0)))
    (finish (stop 142 155 false 133 0)))
    (finish (stop 141 152 false 133 0)))
    (finish (stop 140 151 false 133 0)))
    (finish (stop 139 149 false 133 0)))
    (finish (stop 138 148 false 133 0)))
    (finish (stop 137 144 false 133 0)))
    (finish (stop 136 143 false 133 0)))
    (finish (stop 135 141 false 133 0)))
    (finish (stop 134 140 false 133 0)))
    (finish (stop 133 137 false 133 0))))
    (finish (stop 257 255 true 133 130))) (fork
    (finish (stop 259 261 true 134 20410980409625033271716957136505970622530))
    (finish (stop 132 134 false 133 0)))) (fork (fork
    (finish (stop 259 260 true 134 12086130269120118038077722671512454955042))
    (finish (stop 132 133 false 133 0))) (fork
    (finish (stop 259 260 true 134 18425105546240543075618285759692737085538))
    (finish (stop 132 133 false 133 0))))) (fork (fork (fork
    (finish (stop 259 259 true 134 15060070005908996601423943992351890866194))
    (finish (stop 132 132 false 133 0))) (fork
    (finish (stop 259 259 true 134 11883466101727387165051808589839073280082))
    (finish (stop 132 132 false 133 0)))) (fork (fork
    (finish (stop 257 255 true 133 10783967265623359586656896368109294714930))
    (finish (stop 132 132 false 133 0))) (fork
    (finish (stop 257 255 true 133 10633823966279326983230456482242756608114))
    (finish (stop 132 132 false 133 0)))))) (fork (fork (fork (fork
    (finish (stop 257 255 true 133 10696926312711834221614604919442904776714))
    (finish (stop 132 131 false 133 0))) (fork
    (finish (stop 265 262 true 137 92930689757592883135856396481401093881930))
    (finish (stop 132 131 false 133 0)))) (fork (fork
    (finish (stop 263 261 true 136 49299740123707963343842124245089046757418))
    (finish (stop 132 131 false 133 0))) (fork
    (finish (stop 257 255 true 133 10663399289185541361402566189333994274922))
    (finish (stop 132 131 false 133 0))))) (fork (fork (fork
    (finish (stop 263 261 true 136 50218331538590415997271566792418415083546))
    (finish (stop 132 131 false 133 0))) (fork
    (finish (stop 265 262 true 137 93697146762890758836636497487373388480602))
    (finish (stop 132 131 false 133 0)))) (fork (fork
    (finish (stop 261 259 true 135 22710709776339527572271597217035262623802))
    (finish (stop 132 131 false 133 0))) (fork
    (finish (stop 257 255 true 133 122))
    (finish (stop 132 131 false 133 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 259 257 true 134 15454138564412235034396062924662563213318))
    (finish (stop 132 130 false 133 0))) (fork
    (finish (stop 257 255 true 133 10428358861899699537298825600743807909958))
    (finish (stop 132 130 false 133 0)))) (fork (fork
    (finish (stop 261 258 true 135 25397104649304053638903867420570080509990))
    (finish (stop 132 130 false 133 0))) (fork
    (finish (stop 261 258 true 135 21873796667824009743815563105958667223142))
    (finish (stop 132 130 false 133 0))))) (fork (fork (fork
    (finish (stop 259 257 true 134 11691254051790350713633597957577138765846))
    (finish (stop 132 130 false 133 0))) (fork
    (finish (stop 259 257 true 134 18268885644310590598846454832852472168534))
    (finish (stop 132 130 false 133 0)))) (fork (fork
    (finish (stop 259 257 true 134 16068155785923411346864951900568102633526))
    (finish (stop 132 130 false 133 0))) (fork
    (finish (stop 259 257 true 134 17694683079888800100095479586451946995830))
    (finish (stop 132 130 false 133 0)))))) (fork (fork (fork (fork
    (finish (stop 261 258 true 135 30038158421431463880808627712537134104590))
    (finish (stop 132 130 false 133 0))) (fork
    (finish (stop 259 257 true 134 19431670260431979971268235569932718309454))
    (finish (stop 132 130 false 133 0)))) (fork (fork
    (finish (stop 261 258 true 135 28835748241324714219832605015153534042158))
    (finish (stop 132 130 false 133 0))) (fork
    (finish (stop 259 257 true 134 19273805938881280157105202374064996352110))
    (finish (stop 132 130 false 133 0))))) (fork (fork (fork
    (finish (stop 261 258 true 135 30584677857697336169950207523644137013278))
    (finish (stop 132 130 false 133 0))) (fork
    (finish (stop 259 257 true 134 11355453521290056471984391347317027897438))
    (finish (stop 132 130 false 133 0)))) (fork (fork
    (finish (stop 267 264 true 138 176255622507069070371714927659747920314430))
    (finish (stop 132 130 false 133 0))) (fork
    (finish (stop 257 255 true 133 126))
    (finish (stop 132 130 false 133 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 135 false 133 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 258 274 true 133 129))
    (finish (stop 261 277 true 134 19970304667188594925704014101855386722433)))
    (finish (stop 138 151 false 133 0)))
    (finish (stop 137 149 false 133 0)))
    (finish (stop 136 144 false 133 0)))
    (finish (stop 135 142 false 133 0)))
    (finish (stop 134 139 false 133 0)))) (fork
    (finish (stop 260 262 true 134 19606410051859988180482710858558504697921))
    (finish (stop 133 136 false 133 0)))) (fork (fork
    (finish (stop 264 264 true 136 45409308001225214266132910743166354718753))
    (finish (stop 133 135 false 133 0))) (fork
    (finish (stop 262 263 true 135 25533128239327409982393612060996357062753))
    (finish (stop 133 135 false 133 0))))) (fork (fork (fork
    (finish (stop 264 263 true 136 47086482426220832392204647504399417999377))
    (finish (stop 133 134 false 133 0))) (fork
    (finish (stop 264 263 true 136 46177798412944039738940268214744283873361))
    (finish (stop 133 134 false 133 0)))) (fork (fork
    (finish (stop 260 260 true 134 20216734037250126061269786198762904879153))
    (finish (stop 133 134 false 133 0))) (fork
    (finish (stop 260 260 true 134 12462841688479371224346094997188510744689))
    (finish (stop 133 134 false 133 0)))))) (fork (fork (fork (fork
    (finish (stop 260 259 true 134 20293805564788596537015483736346207223817))
    (finish (stop 133 133 false 133 0))) (fork
    (finish (stop 262 261 true 135 23563893543001216695582604515021506478153))
    (finish (stop 133 133 false 133 0)))) (fork (fork
    (finish (stop 262 261 true 135 26701849684009922464687051150824002551849))
    (finish (stop 133 133 false 133 0))) (fork
    (finish (stop 260 259 true 134 19238082936494560543020912559319962091625))
    (finish (stop 133 133 false 133 0))))) (fork (fork (fork
    (finish (stop 266 266 true 137 96018645073480863541727943366836188348441))
    (finish (stop 133 133 false 133 0))) (fork
    (finish (stop 264 262 true 136 49417220607577467481532280895016515141721))
    (finish (stop 133 133 false 133 0)))) (fork (fork
    (finish (stop 272 270 true 140 705180961061899538124076781962156245516345))
    (finish (stop 133 133 false 133 0))) (fork
    (finish (stop 258 258 true 133 121))
    (finish (stop 133 133 false 133 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 261 267 true 135 25365379090271695700455228853210996639749))
    (finish (stop 133 138 false 133 0)))
    (finish (stop 258 257 true 133 133))) (fork
    (finish (stop 264 265 true 136 51736818992157530509823147173512407416901))
    (finish (stop 133 136 false 133 0)))) (fork (fork
    (finish (stop 262 263 true 135 25764621062450632377002874349518028013605))
    (finish (stop 133 135 false 133 0))) (fork
    (finish (stop 260 258 true 134 17117476207312917451942258431517865803877))
    (finish (stop 133 135 false 133 0))))) (fork (fork (fork
    (finish (stop 262 262 true 135 27379643390448139987373414745355275206677))
    (finish (stop 133 134 false 133 0))) (fork
    (finish (stop 266 265 true 137 89809541114888981822466560490617587105877))
    (finish (stop 133 134 false 133 0)))) (fork (fork
    (finish (stop 258 257 true 133 10681210232323978363267204787708371140661))
    (finish (stop 133 134 false 133 0))) (fork
    (finish (stop 260 258 true 134 19736377281414430880875727231042556264565))
    (finish (stop 133 134 false 133 0)))))) (fork (fork (fork (fork
    (finish (stop 258 257 true 133 10205953015067658467484683718334945427469))
    (finish (stop 133 133 false 133 0))) (fork
    (finish (stop 262 261 true 135 29697620587262963964891242275167780470861))
    (finish (stop 133 133 false 133 0)))) (fork (fork
    (finish (stop 258 257 true 133 10598306311642839555669104936400633987117))
    (finish (stop 133 133 false 133 0))) (fork
    (finish (stop 264 262 true 136 52087128242827713395608583464145582555245))
    (finish (stop 133 133 false 133 0))))) (fork (fork (fork
    (finish (stop 260 258 true 134 15086604632909208246685785235953943576605))
    (finish (stop 133 133 false 133 0))) (fork
    (finish (stop 262 261 true 135 23775110106065428596180522096539866234973))
    (finish (stop 133 133 false 133 0)))) (fork (fork
    (finish (stop 260 258 true 134 18703936246805985456431071428283092435005))
    (finish (stop 133 133 false 133 0))) (fork
    (finish (stop 258 257 true 133 125))
    (finish (stop 133 133 false 133 0)))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 263 268 true 136 49296490260401182700398716386020088168963))
    (finish (stop 133 137 false 133 0)))
    (finish (stop 258 256 true 133 131))) (fork
    (finish (stop 264 265 true 136 52453048463503001045086897035919042281539))
    (finish (stop 133 135 false 133 0)))) (fork (fork
    (finish (stop 260 261 true 134 19056098831722959059032845775966144823331))
    (finish (stop 133 134 false 133 0))) (fork
    (finish (stop 260 261 true 134 20041603856094971455605078192507594997859))
    (finish (stop 133 134 false 133 0))))) (fork (fork (fork
    (finish (stop 260 260 true 134 15192904164914181592962854673633391935507))
    (finish (stop 133 133 false 133 0))) (fork
    (finish (stop 262 261 true 135 24935960609345456568230889182767028895827))
    (finish (stop 133 133 false 133 0)))) (fork (fork
    (finish (stop 262 261 true 135 31337906125475958922708374871793857462323))
    (finish (stop 133 133 false 133 0))) (fork
    (finish (stop 260 260 true 134 13100871126456130843339922386123076141171))
    (finish (stop 133 133 false 133 0)))))) (fork (fork (fork (fork
    (finish (stop 260 259 true 134 19179790809505313375211974409949268803595))
    (finish (stop 133 132 false 133 0))) (fork
    (finish (stop 260 259 true 134 11454719435097716173869382205353177907275))
    (finish (stop 133 132 false 133 0)))) (fork (fork
    (finish (stop 264 262 true 136 46859028399117419723257750905053463445547))
    (finish (stop 133 132 false 133 0))) (fork
    (finish (stop 262 260 true 135 27919769437464265452408015397658497646699))
    (finish (stop 133 132 false 133 0))))) (fork (fork (fork
    (finish (stop 264 262 true 136 48871987210917763107230023995935781027867))
    (finish (stop 133 132 false 133 0))) (fork
    (finish (stop 262 260 true 135 28396476189581284333021266600501195047003))
    (finish (stop 133 132 false 133 0)))) (fork (fork
    (finish (stop 260 259 true 134 17473163421030252967131096402905295487035))
    (finish (stop 133 132 false 133 0))) (fork
    (finish (stop 258 256 true 133 123))
    (finish (stop 133 132 false 133 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 262 259 true 135 23880122640896601476769401806670644256775))
    (finish (stop 133 131 false 133 0))) (fork
    (finish (stop 262 259 true 135 24809055434782218707450198728478845567047))
    (finish (stop 133 131 false 133 0)))) (fork (fork
    (finish (stop 260 258 true 134 11712463476679524669648450941138900090919))
    (finish (stop 133 131 false 133 0))) (fork
    (finish (stop 258 256 true 133 10459736637206371282501086001316665229415))
    (finish (stop 133 131 false 133 0))))) (fork (fork (fork
    (finish (stop 262 259 true 135 29471367156700824590577077131770052214807))
    (finish (stop 133 131 false 133 0))) (fork
    (finish (stop 262 259 true 135 23019001131020086489466262602770527813719))
    (finish (stop 133 131 false 133 0)))) (fork (fork
    (finish (stop 260 258 true 134 14774679216632193286460978303739587723319))
    (finish (stop 133 131 false 133 0))) (fork
    (finish (stop 260 258 true 134 13611294676837538538534984297270728458359))
    (finish (stop 133 131 false 133 0)))))) (fork (fork (fork (fork
    (finish (stop 260 258 true 134 18173060925440487227439213552747973443599))
    (finish (stop 133 131 false 133 0))) (fork
    (finish (stop 260 258 true 134 16723897274314149393527802565912048959567))
    (finish (stop 133 131 false 133 0)))) (fork (fork
    (finish (stop 262 259 true 135 30293646294640650438055077226036781383727))
    (finish (stop 133 131 false 133 0))) (fork
    (finish (stop 260 258 true 134 14387563826375929408310807620474449690735))
    (finish (stop 133 131 false 133 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 698062544442916350785755812269330014404639))
    (finish (stop 133 131 false 133 0))) (fork
    (finish (stop 260 258 true 134 18412282357852007172722812741117676617823))
    (finish (stop 133 131 false 133 0)))) (fork (fork
    (finish (stop 260 258 true 134 15972711001608377115407134919923026886719))
    (finish (stop 133 131 false 133 0))) (fork
    (finish (stop 258 256 true 133 127))
    (finish (stop 133 131 false 133 0)))))))))).

Theorem result : confirms 9985152333594297462852007050927693361216 2 data=true.
Proof. vm_compute;reflexivity. Qed.
