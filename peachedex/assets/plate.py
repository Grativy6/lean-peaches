"""Botanical plates for the peach, pear and Christmas bell. Measurements use a fixed viewBox."""
import math,random
def illustration(pear=False, bell=False):
    rng=random.Random(151)
    leaf="M0 0 C28 -43 85 -53 144 -22 Q172 -9 195 -12 C124 44 54 53 0 0Z"
    if pear:
        fruit="M276 155 C223 147 226 200 191 235 C126 297 126 365 192 408 C228 430 260 422 282 422 C353 429 418 382 404 308 C391 246 343 235 326 191 Q315 152 276 155Z"
        highlights="""<path d="M259 168C223 178 239 210 191 266C229 232 244 181 259 168" fill="#fff9b8" opacity=".85"/>
<path d="M176 287Q151 316 168 352Q160 319 176 287" fill="#fffad1" opacity=".85"/>
<path d="M318 196C344 264 407 267 380 367C414 276 348 246 318 196" fill="#567339" opacity=".47"/>"""
    else:
        fruit="M276 155 C220 125 161 163 139 231 C119 300 147 364 205 391 Q247 411 282 420 Q298 422 316 407 C359 385 424 316 410 238 C400 179 344 116 276 155Z"
        highlights="""<path d="M261 154C350 183 351 365 285 420C333 355 343 193 261 154" fill="#b54d2a" opacity=".6"/>
<path d="M274 159C330 165 345 286 325 344Q345 212 274 159" fill="#ffe3ad" opacity=".9"/>
<path d="M179 184Q103 298 198 379Q122 292 179 184" fill="#fff3bc" opacity=".72"/>"""
    def dot(x,y,r,c,o):
        return f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r:.2f}" fill="{c}" opacity="{o:.2f}"/>'
    s=['''<svg class="plate" viewBox="0 0 560 492" role="img" aria-label="Botanical plate with a brass tag numbered ENTRYID." xmlns="http://www.w3.org/2000/svg">
<defs>
<radialGradient id="flesh" cx=".33" cy=".24" r=".78"><stop stop-color="#ffe4a7"/><stop offset=".3" stop-color="#ffbc70"/><stop offset=".62" stop-color="#ff9057"/><stop offset=".83" stop-color="#e66442"/><stop offset="1" stop-color="#af412a"/></radialGradient>
<radialGradient id="cheek" cx=".68" cy=".54" r=".58"><stop stop-color="#db3e22" stop-opacity=".8"/><stop offset=".48" stop-color="#fc7351" stop-opacity=".62"/><stop offset="1" stop-color="#ff9360" stop-opacity="0"/></radialGradient>
<linearGradient id="blade" x1=".2" y1="0" x2=".62" y2="1"><stop stop-color="#2d7550"/><stop offset=".46" stop-color="#2f6446"/><stop offset=".5" stop-color="#214831"/><stop offset="1" stop-color="#12382e"/></linearGradient>
<linearGradient id="rim" x2=".8" y2="1"><stop stop-color="#f5d891"/><stop offset=".34" stop-color="#bb753d"/><stop offset=".55" stop-color="#f4c68b"/><stop offset="1" stop-color="#a85f2c"/></linearGradient>
<radialGradient id="glow"><stop stop-color="#ffdda0" stop-opacity=".6"/><stop offset="1" stop-color="#f5c077" stop-opacity="0"/></radialGradient>
<radialGradient id="petal" cx=".5" cy=".8" r=".6"><stop stop-color="#eda08a"/><stop offset="1" stop-color="#fff8e3"/></radialGradient>
<radialGradient id="floor"><stop stop-color="#653e14" stop-opacity=".24"/><stop offset="1" stop-color="#9f743e" stop-opacity="0"/></radialGradient>
<pattern id="gridPaper" patternUnits="userSpaceOnUse" width="23" height="23"><path d="M23 0H0V23" fill="none" stroke="#b99764" stroke-width=".6" opacity=".38"/></pattern>
<filter id="grain" filterUnits="objectBoundingBox" x="0" y="0" width="1" height="1"><feTurbulence type="fractalNoise" baseFrequency=".73" numOctaves="3" stitchTiles="stitch" result="noise"/><feColorMatrix type="saturate" values="0"/><feComponentTransfer><feFuncA type="linear" slope=".3"/></feComponentTransfer><feBlend in="SourceGraphic" mode="soft-light"/></filter>
<filter id="lumen" x="-100%" y="-100%" width="300%" height="300%"><feGaussianBlur stdDeviation="4"/></filter>
<clipPath id="clipFruit"><path d="'''+fruit+'''"/></clipPath>
<clipPath id="clipLeaf"><path d="'''+leaf+'''"/></clipPath>
<g id="bladeShape"><path d="'''+leaf+'''" fill="url(#blade)" stroke="#1c4936" stroke-width="1.7"/>
<g clip-path="url(#clipLeaf)">''']
    for i in range(1,24):
        x=i*7.6;y=math.sin(x/180*math.pi)*6-x*.066
        amp=math.sin(x/194*math.pi)*44
        s.append(f'<path d="M{x:.1f} {y:.1f} q10 -3 {amp*.95+9:.1f} {-amp-8:.1f} M{x:.1f} {y:.1f} q15 6 {amp+6:.1f} {amp:.1f}" fill="none" stroke="#cbd08a" stroke-width="{.5 if i%2 else 1}" opacity=".46"/>')
    s.append('''<path d="M0 0Q74 -55 198 -12" fill="none" stroke="#c3ce7e" stroke-width="7" opacity=".18"/>
</g><path d="M0 0 Q72 17 192 -12 Q87 24 0 0" fill="#d7c77c"/>
</g><g id="bloom">''')
    for j in range(5):
        s.append(f'<path d="M0 2 C-11 -2 -14 -21 -3 -23 Q0 -24 2 -21 Q15 -25 10 -10 Q8 -3 0 2" transform="rotate({72*j})" fill="url(#petal)" stroke="#ac6747" stroke-width=".8"/>')
    for j in range(11):
        t=j*math.pi*2/11;x=math.cos(t)*8;y=math.sin(t)*8
        s.append(f'<path d="M0 0 L{x:.2f} {y:.2f}" stroke="#a86833" stroke-width=".7"/>'+dot(x,y,1.45,'#b05a1e',1))
    s.append('''<circle r="3.7" fill="#f5ba55"/></g>
<path id="shimmer" d="M0 -12 Q1 -1 10 0 Q1 1 0 12 Q-1 1 -10 0 Q-1 -1 0 -12" fill="#c88a4f"/>
</defs>
<circle cx="278" cy="240" r="225" fill="url(#glow)"/>
<circle cx="278" cy="240" r="203" fill="url(#gridPaper)"/>
<g fill="none" stroke="#a87540" opacity=".58"><circle cx="278" cy="240" r="212" stroke-dasharray="1 5"/>
<circle cx="278" cy="240" r="201" stroke-width=".9"/><circle cx="278" cy="240" r="176" stroke-width=".75" stroke-dasharray="8 6 2 6"/>
<path d="M32 240H525 M278 16V463" stroke-width=".75" stroke-dasharray="5 9"/></g>''')
    for i in range(72):
        z=28 if i%9==0 else 30 if i%3==0 else 31
        s.append(f'<path transform="rotate({i*5} 278 240)" d="M278 {z}V{39 if i%9==0 else 36}" stroke="#a47141" stroke-width="{1.6 if i%3==0 else .77}" opacity=".66"/>')
    s.append('''<ellipse cx="273" cy="426" rx="156" ry="24" fill="url(#floor)"/>
<path d="M222 316 C151 351 110 384 58 439 M137 363Q96 365 61 340 M114 381Q91 390 84 418 M131 371Q131 399 154 426" fill="none" stroke="#724628" stroke-width="4.6" stroke-linecap="round"/>
<use href="#bladeShape" transform="translate(178 343) rotate(161) scale(.76 .68)"/>
<use href="#bladeShape" transform="translate(153 351) rotate(202) scale(.55 .6)"/>
<use href="#bladeShape" transform="translate(124 373) rotate(62) scale(.54 .43)"/>
<use href="#bloom" transform="translate(105 387) rotate(24) scale(.95)"/>
<use href="#bloom" transform="translate(71 421) scale(.57)"/>
<use href="#bloom" transform="translate(132 408) scale(.54)"/>
<path d="M273 162 Q277 85 360 52Q423 32 483 1" fill="none" stroke="#764426" stroke-width="10" stroke-linecap="round"/>
<path d="M274 157Q277 89 361 53Q407 38 479 2" fill="none" stroke="#cb8e4f" stroke-width="3"/>
<path d="M329 70 Q430 65 473 144 M314 81 Q296 45 245 38" fill="none" stroke="#86502a" stroke-width="4"/>
<use href="#bladeShape" transform="translate(330 67) rotate(29) scale(1.1 .97)"/>
<use href="#bladeShape" transform="translate(348 60) rotate(-1) scale(.78 .58)"/>
<use href="#bladeShape" transform="translate(316 80) rotate(209) scale(.76 .65)"/>
<use href="#bladeShape" transform="translate(287 118) rotate(172) scale(1.14 1.05)"/>
<use href="#bladeShape" transform="translate(281 121) rotate(195) scale(.71 .54)"/>
<use href="#bloom" transform="translate(350 62) rotate(-13) scale(1.25)"/>
<use href="#bloom" transform="translate(387 46) rotate(38) scale(.71)"/>
<use href="#bloom" transform="translate(393 75) rotate(26) scale(.64)"/>
''')
    if bell:
        s.append(bell_art())
    else:
        s.append('''<g clip-path="url(#clipFruit)">
<path d="'''+fruit+'''" fill="url(#flesh)"/>
<ellipse cx="323" cy="275" rx="111" ry="151" fill="url(#cheek)"/>
'''+highlights+'''
<rect x="111" y="120" width="327" height="320" style="mix-blend-mode:multiply" opacity=".56" filter="url(#grain)" fill="#fff7d5"/>''')
        for i in range(290):
            ang=rng.random()*6.28;rr=rng.random()**.53
            x=270+rr*142*math.cos(ang);y=275+rr*143*math.sin(ang)
            s.append(dot(x,y,rng.random()*.98+.26,rng.choice(['#ffe5a7','#b74227','#a23817','#fff3d0']),.2+rng.random()*.37))
        for i in range(26):
            path=f'M {137+i*1.1} {264+4*i} q 11 {79-i} {117-i*1.7} {132-i*2}'
            s.append(f'<path fill="none" d="{path}" stroke="#862d14" opacity=".25" stroke-width=".68"/>')
        s.append('''</g><path d="'''+fruit+'''" fill="none" stroke="#944322" stroke-width="1.5"/>
'''+('' if pear else '<path d="M234 166Q289 181 309 146 Q287 188 234 166" fill="#b64e26" opacity=".73"/>')+'''
<path d="M270 168 Q270 124 290 101 L295 107 Q282 142 284 168 Q279 171 270 168" fill="#7a4d27"/>
<path d="M274 163Q274 137 288 113" fill="none" stroke="#d59951" stroke-width="2"/>
''')
    s.append('''<use href="#bladeShape" transform="translate(287 110) rotate(25) scale(.87 .8)"/>
<g fill="none" stroke="#754b30"><path d="M280 113 Q326 121 367 230Q386 269 427 295" stroke-width="3.2"/><path d="M291 124 Q335 138 365 232Q378 276 425 295" stroke="#edc88b" stroke-width="1.6"/></g>
<g id="etched">ETCHING</g><g id="returnLoop" opacity="0">
<path d="M426 291 C546 182 548 449 455 332" fill="none" stroke="#fff1ab" stroke-width="14" filter="url(#lumen)"/>
<path d="M426 291 C546 182 548 449 455 332" fill="none" stroke="#1b5b42" stroke-width="5" stroke-dasharray="10 4"/>
<path d="M450 326l6 21 12-11Z" fill="#1b5b42"/></g>
<g transform="translate(418 305) rotate(9)">
<circle cy="4" r="46" fill="#63331b" opacity=".24"/><circle r="45" fill="url(#rim)" stroke="#945426" stroke-width="2"/>
<circle r="39" fill="#19493a" stroke="#673c1d"/><circle r="34" fill="none" stroke="#dba664" stroke-dasharray="1 4"/>
<circle cy="-29" r="4.7" fill="#62361d" stroke="#f9d58c"/>
<text y="8" text-anchor="middle" font-family="Georgia,serif" font-size="32" fill="#ffedbf">ENTRYID</text>
<path d="M-10 18H10" stroke="#e6bd7e"/></g>
<g><use href="#shimmer" transform="translate(112 194) scale(.91)"/><use href="#shimmer" transform="translate(139 168) scale(.45)"/><use href="#shimmer" transform="translate(449 374) scale(.78)"/><use href="#shimmer" transform="translate(75 220) scale(.44)"/></g>
</svg>''')
    art=''.join(s)
    if pear:
        palette={'#ffe4a7':'#fffbc1','#ffbc70':'#e9f299','#ff9057':'#c1dc62','#e66442':'#96bb46','#af412a':'#42783f',
                 '#db3e22':'#90ad3c','#fc7351':'#d5ca55','#ff9360':'#efdb75','#944322':'#526e29','#862d14':'#486623',
                 '#b74227':'#906027','#a23817':'#627127','#eda08a':'#eee9bb'}
        for old,new in palette.items():
            art=art.replace(old,new)
        art=art.replace('Botanical plate','Our first pear, a botanical plate')
    if bell:
        art=art.replace('Botanical plate','A Christmas bell engraved with the three reviewers’ triangle,')
    return art

def bell_art():
    return """
<defs>
<linearGradient id="brass" x1="0" x2="1" y1=".06" y2="0">
<stop stop-color="#914415"/><stop offset=".12" stop-color="#e19a34"/><stop offset=".27" stop-color="#fff1ab"/>
<stop offset=".47" stop-color="#ffcb5e"/><stop offset=".65" stop-color="#e69a32"/><stop offset=".88" stop-color="#ad5c21"/><stop offset="1" stop-color="#fac457"/>
</linearGradient>
<linearGradient id="ribbon" x2=".12" y2="1"><stop stop-color="#ff9771"/><stop offset=".5" stop-color="#d6342a"/><stop offset="1" stop-color="#8f2227"/></linearGradient>
<radialGradient id="clapper" cx=".34" cy=".27" r=".66"><stop stop-color="#fff9b7"/><stop offset=".56" stop-color="#e49932"/><stop offset="1" stop-color="#8a3915"/></radialGradient>
</defs>
<ellipse cx="269" cy="382" rx="150" ry="23" fill="#6f3115" stroke="#d39934" stroke-width="5"/>
<circle cx="269" cy="399" r="27" fill="url(#clapper)" stroke="#934b16" stroke-width="2"/>
<circle cx="269" cy="156" r="27" stroke="#a65b1f" stroke-width="13" fill="none"/>
<circle cx="269" cy="156" r="27" stroke="url(#brass)" stroke-width="10" fill="none"/>
<path d="M115 382 Q114 366 138 349 C181 308 142 171 268 169 C394 171 357 308 399 349 Q424 366 423 382 Q278 412 115 382Z" stroke="#8e491c" stroke-width="2.3" fill="url(#brass)"/>
<path d="M160 312C172 288 155 191 254 179 Q179 202 174 293Z" fill="#fff8c3" opacity=".7"/>
<path d="M187 274Q195 215 216 208 M185 284L184 291" fill="none" stroke="#fffbd0" stroke-linecap="round" stroke-width="6"/>
<path d="M331 215C363 243 341 300 377 345Q352 341 348 295Z" fill="#89421c" opacity=".4"/>
<g stroke="#9a4a1b" fill="none" stroke-width="3.3"><path d="M146 337Q277 362 392 337 M139 348Q277 372 399 348 M117 371Q269 401 420 371"/>
<path d="M146 341Q277 366 392 341 M138 352Q277 376 400 352 M117 375Q269 405 421 375" stroke="#fff4b0" stroke-width="2.3"/></g>
<path d="M271 174Q253 220 222 233L221 210L196 215Q225 190 245 162 M269 171Q284 208 330 227L322 204L344 202Q306 177 293 159" fill="url(#ribbon)" stroke="#992729" stroke-width="2"/>
<path d="M266 163C213 115 171 131 202 175C214 191 251 175 266 163 M274 163C321 111 380 131 337 174C324 186 290 174 274 163" fill="url(#ribbon)" stroke="#98241b" stroke-width="2"/>
<path d="M244 164Q184 168 197 151Q210 151 244 164M298 164Q355 143 343 163Q333 175 298 164" fill="#811d27"/>
<rect x="254" y="145" width="33" height="35" rx="12" fill="url(#ribbon)" stroke="#98241b" stroke-width="2"/>
<g stroke="#804421" stroke-width="3.1" fill="none"><path d="M269 232L208 315H330Z"/><path d="M269 232L330 315" stroke="#d78e32" stroke-width="4" stroke-dasharray="4 5"/></g>
<g fill="#fff1bd" stroke="#a4581f" stroke-width="2.2">
<circle cx="269" cy="231" r="21"/><circle cx="209" cy="315" r="21"/><circle cx="329" cy="315" r="21"/></g>
<g font-family="Georgia,serif" font-size="30" fill="#633318" text-anchor="middle">
<text x="269" y="241">A</text><text x="209" y="325">B</text><text x="329" y="325">C</text></g>
<g fill="#69391b" font-family="Georgia,serif" text-anchor="middle" font-size="26" font-weight="bold">
<text x="215" y="272">=</text><text x="269" y="304">=</text><text x="320" y="272">≠</text></g>
"""
