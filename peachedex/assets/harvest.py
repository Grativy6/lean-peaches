"""The reader's basket. Geometry only, no renderer or network required."""
from math import cos, sin, sqrt, pi


def harvest():
    seeds = []
    for n in range(144):
        theta = n * pi * (3 - sqrt(5))
        r = 1.88 * sqrt(n)
        x, y = r*cos(theta), r*sin(theta)
        color = ('#ffc368', '#ffd370', '#e9a744')[n%3]
        seeds.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="1.37" fill="{color}"/>')
    petals = ''.join(f'<use xlink:href="#petal" transform="rotate({i*15})"/>' for i in range(24))
    return '''<g transform="translate(580 6)" xmlns:xlink="http://www.w3.org/1999/xlink">
<defs>
 <radialGradient id="peach" cx=".27" cy=".27" r=".78"><stop stop-color="#ffe9af"/><stop offset=".5" stop-color="#ffae63"/><stop offset=".84" stop-color="#f16c43"/><stop offset="1" stop-color="#ad412b"/></radialGradient>
 <radialGradient id="pear" cx=".3" cy=".42" r=".75"><stop stop-color="#fff4a0"/><stop offset=".59" stop-color="#c6d571"/><stop offset="1" stop-color="#688946"/></radialGradient>
 <radialGradient id="apple" cx=".33" cy=".26" r=".78"><stop stop-color="#ffbd81"/><stop offset=".48" stop-color="#e65338"/><stop offset="1" stop-color="#9c2a2c"/></radialGradient>
 <linearGradient id="wood" x1="0" x2="1"><stop stop-color="#9e552a"/><stop offset=".33" stop-color="#ffd282"/><stop offset=".69" stop-color="#e99a50"/><stop offset="1" stop-color="#944024"/></linearGradient>
 <pattern id="weave" width="34" height="20" patternUnits="userSpaceOnUse" patternTransform="skewX(-9)">
  <path d="M0 0h34v20H0Z" fill="#915132"/><path d="M1 1h29v8H1Zm16 10h17v8H17Zm-17 0h13v8H0Z" fill="#f8bd69"/>
  <path d="M1 3h29M17 13h17M0 13h13" stroke="#ffe4a7"/>
 </pattern>
 <g id="blade"><path d="M0 0Q29 -34 88 -6Q49 27 0 0" fill="#225b43"/><path d="M0 0Q29 -34 88 -6Q41 -6 0 0" fill="#427655"/>
 <path d="M0 0Q50 -9 82 -6M24 -4L40 -16M37 -5L53 6M53 -6l11 -6" fill="none" stroke="#b2b866" stroke-width="1.2"/></g>
 <path id="petal" d="M-4 -19Q-12 -34 0 -49Q12 -36 4 -19Z" fill="#ffc14e" stroke="#d98228" stroke-width="1.1"/>
</defs>
<ellipse cx="232" cy="231" rx="177" ry="9" fill="#856336" opacity=".13"/>
<ellipse cx="228" cy="135" rx="196" ry="108" fill="none" stroke="#c68440" stroke-dasharray="1 6" stroke-width="1.5"/>
<path d="M85 178C85 -22 366 -18 366 178" fill="none" stroke="#905028" stroke-width="13"/>
<path d="M85 178C85 -22 366 -18 366 178" fill="none" stroke="#e2a45e" stroke-width="9"/>
<path d="M85 178C85 -22 366 -18 366 178" fill="none" stroke="#ffdda0" stroke-dasharray="3 9" stroke-width="8"/>
<use xlink:href="#blade" transform="translate(117 157) rotate(196) scale(1.21)"/>
<use xlink:href="#blade" transform="translate(329 142) rotate(15) scale(1.34)"/>
<use xlink:href="#blade" transform="translate(133 173) rotate(165) scale(1.12)"/>
<use xlink:href="#blade" transform="translate(338 163) rotate(39) scale(1.03)"/>
<use xlink:href="#blade" transform="translate(278 51) rotate(-15)"/>
<path d="M269 80Q269 43 289 21" stroke="#744327" stroke-width="6" stroke-linecap="round" fill="none"/>
<path d="M268 54C234 56 246 83 220 108C175 155 222 199 268 192C324 194 354 151 316 106C293 83 304 52 268 54" fill="url(#pear)" stroke="#6a7830" stroke-width="2"/>
<path d="M261 63Q249 68 249 84M222 122Q206 144 224 164" stroke="#fefabe" stroke-width="5" fill="none" stroke-linecap="round"/>
<path d="M158 93Q154 65 129 39" fill="none" stroke="#82451f" stroke-width="6" stroke-linecap="round"/>
<use xlink:href="#blade" transform="translate(146 64) rotate(205) scale(1.10)"/>
<use xlink:href="#blade" transform="translate(150 72) rotate(-31) scale(.86)"/>
<path d="M160 84C90 53 65 159 134 184Q172 212 213 172C251 121 224 62 160 84" fill="url(#peach)" stroke="#b1462b" stroke-width="2"/>
<path d="M161 84C201 97 205 157 172 187Q209 126 161 84" fill="#ad3a23"/>
<path d="M116 100Q102 114 104 134M164 88Q191 110 183 141" fill="none" stroke="#fff2bd" stroke-width="4.2" stroke-linecap="round"/>
<path d="M341 124Q340 100 361 76" fill="none" stroke="#62311c" stroke-width="5" stroke-linecap="round"/>
<use xlink:href="#blade" transform="translate(348 94) rotate(-11) scale(.85)"/>
<path d="M340 116C292 88 292 173 328 178Q342 176 355 178C386 170 387 88 340 116" fill="url(#apple)" stroke="#a4322c" stroke-width="2"/>
<path d="M321 118Q311 122 313 136" stroke="#ffe8a9" stroke-width="4" fill="none" stroke-linecap="round"/>
<g transform="translate(83 126) scale(.97)">''' + petals + '<circle r="24" fill="#764226"/>' + ''.join(seeds) + '''</g>
<path d="M71 156Q226 176 385 156L353 215Q345 231 317 231H142Q115 231 108 218Z" fill="url(#wood)" stroke="#874720" stroke-width="2"/>
<path d="M78 164Q226 183 379 164L352 213Q347 228 315 228H144Q117 228 110 215Z" fill="url(#weave)" opacity=".81"/>
<path d="M68 152Q226 173 388 152L386 166Q224 188 69 166Z" fill="url(#wood)" stroke="#9e5423" stroke-width="2"/>
<path d="M72 155Q226 176 382 155" fill="none" stroke="#ffe4aa" stroke-width="3"/>
<g transform="translate(225 193)"><circle r="31" fill="#174335" stroke="#9a5328" stroke-width="2"/><circle r="27" fill="none" stroke="#f4bc66" stroke-width="1.5"/>
<path d="M0 15V-3L-12 -13M0 -3L12 -13" fill="none" stroke="#ffe5a6" stroke-width="2.2"/>
<g fill="#ffcf77"><circle cy="14" r="3"/><circle cx="-12" cy="-13" r="3"/><circle cx="12" cy="-13" r="3"/></g></g>
</g>'''
