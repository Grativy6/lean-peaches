"""Two Beats Early. Original stereo arrangement, no samples or network.
Usage: python -B score.py new-output.wav. Requires NumPy.
"""
from pathlib import Path
from math import isqrt
import sys
import wave
import numpy as np

SR = 32000
BEAT = .300
START = .200
rng = np.random.default_rng(17351)
song = np.zeros((round(SR*(START+114*BEAT+2.4)),2))
TAU = np.pi * 2
prime = [n>=2 and all(n % i for i in range(2,isqrt(n)+1)) for n in range(400)]
pi = np.cumsum(prime).tolist()


def bits(n):
    out=[]
    for _ in range(4):
        out.append(prime[n])
        n=pi[n]
    return out


def hz(m):
    return 440*2**((m-69)/12)


def seconds(s):
    return np.arange(round(SR*s))/SR


def stamp(t,y,amp,pan=0):
    i=round(t*SR)
    n=min(len(y),len(song)-i)
    assert i>=0 and n>0
    angle=(1+pan)*np.pi/4
    song[i:i+n,0]+=amp*np.cos(angle)*y[:n]
    song[i:i+n,1]+=amp*np.sin(angle)*y[:n]


def noise(t,f,w):
    a=rng.normal(size=len(t))
    b=np.fft.rfftfreq(len(t),1/SR)
    a=np.fft.irfft(np.fft.rfft(a)*np.exp(-.5*((b-f)/w)**2),len(t))
    return a/np.std(a)


def drum(high,soft):
    # Inharmonic membrane modes, pitch relaxation and a short palm transient.
    t=seconds(.55)
    f=(322 if high else 190)*rng.uniform(.988,1.012)
    p=TAU*f*(t+.0026*(1-np.exp(-94*t)))
    y=np.zeros_like(t)
    for ratio,level,decay in ((1,.83,15),(1.59,.51,24),(2.14,.22,31),(2.30,.20,38),(2.65,.13,63)):
        y+=level*np.sin(p*ratio+.09)*np.exp(-t*decay*(1+.38*high+.24*soft))
    y+=.38*noise(t,2100+high*1260,1350)*np.exp(-200*t)
    y+=.085*noise(t,770,440)*np.exp(-31*t)
    return np.tanh(y*1.18)*(1-np.exp(-5500*t))*np.minimum(1,(.55-t)*80)


def mallet(m):
    t=seconds(1.45)
    f=hz(m)
    y=sum(a*np.sin(TAU*f*r*t+.13)*np.exp(-d*t) for r,a,d in
        [(1,.85,4.6),(1.003,.17,3),(2.006,.14,5),(3.02,.08,9),(4.17,.21,17),(7.72,.05,22)])
    return y*np.minimum(1,t*540)*np.minimum(1,(1.45-t)*22)


def string(m):
    t=seconds(1.14)
    f=hz(m)
    place=rng.uniform(.175,.22)
    bend=t+.00035*(1-np.exp(-46*t))
    y=sum(np.sin(n*place*np.pi)*np.exp(-(3.8+.69*n)*t)*np.sin(
        TAU*f*n*(1+.00006*n*n)*bend)/n**.60 for n in range(1,17))
    y+=noise(t,1270,760)*np.exp(-120*t)*.092
    return y*(1-np.exp(-1800*t))*np.minimum(1,(1.14-t)*25)


def air(notes,length):
    # Soft brass breath under the two solo hand drums in the middle passage.
    t=seconds(length)
    y=0
    env=np.minimum(1,t/.29)*np.minimum(1,(length-t)/.55)
    for j,m in enumerate(notes):
        f=hz(m)
        v=TAU*(f*t+.015*np.sin(TAU*4.7*t+j)+.4*np.sin(t*.87+j))
        y+=np.sin(v)+.42*np.sin(2*v+.02)+env*(.26*np.sin(3*v)+.10*np.sin(4*v))
    return env**1.25*y/len(notes)


# start tick, first integer, size, bars, active count layers, musical section
passages=[(0,5,6,4,2,0),(24,5,6,4,4,1),(48,350,14,3,2,2),(90,5,6,4,4,3)]
echoes=[]
for start,first,w,bars,depth,part in passages:
    rows=[bits(n) for n in range(first,first+w*bars)]
    breaks=[next((first+i for i in range(w,len(rows)) if rows[i][v]!=rows[i-w][v]),None)
            for v in range(depth)]
    assert breaks==([379,381] if part==2 else [25,23,17,11][:depth])
    print(f"{START+start*BEAT:.2f}s   {first}..{first+w*bars-1}   breaks {breaks}")
    for j,(low,high,third,fourth) in enumerate(rows):
        k,phase=divmod(j,w)
        t=START+(j+start)*BEAT+(.014 if phase%2 else 0)
        # A quiet brush carries the beat through all rests.
        v=seconds(.087)
        env=(1-np.exp(-1100*v))*np.exp(-68*v)*np.minimum(1,(.087-v)*55)
        stamp(t,noise(v,6320,1880)*env,.054 if phase==0 else rng.uniform(.014,.026),.18)
        if low:
            stamp(t,drum(False,phase!=0),(.34 if phase==0 else .30)*rng.uniform(.93,1.05),-.29)
        if high:
            stamp(t+.009,drum(True,phase%2),(.225 if phase%2 else .195)*rng.uniform(.92,1.06),.33)
        if depth==4:
            if third:
                m=([74,78,81,76,74,69] if part==1 else [78,81,86,81,78,76])[phase]
                y=mallet(m)
                stamp(t+.015,y,.15 if phase%3==0 else .102,(-.47,.40)[phase%2])
                echoes.append((t+.24,y,.026,(-.54,.49)[(phase+1)%2]))
            if fourth:
                m=[[38,45,50,54,57,62],[35,42,50,54,57,50],
                   [31,38,47,50,54,57],[38,45,50,52,57,62]][k][phase]
                if part==3 and k==3:
                    m=[38,45,54,57,62,69][phase]
                stamp(t+.003,string(m),.26 if phase%3==0 else .172,-.08)
        if part==2 and phase==0:
            stamp(t,air([[47,54,62],[43,54,59],[45,52,61]][k],w*BEAT+.31),.204,-.07)
        if part==3 and phase==0:
            stamp(t,air([[50,57,64],[47,54,62],[43,50,59],[38,54,62]][k],w*BEAT+.46),.175,.08)
for e in echoes:
    stamp(*e)
# A reversed chime leads into the final 17. Backing parts are musical choices.
pick=mallet(81)[::-1]
stamp(START+102*BEAT-len(pick)/SR,pick,.091,.25)
dry=song.copy()
for side in range(2):
    for delay in [.021,.035,.047,.067,.098,.133,.17,.214,.281,.351,.410,.472,.551]:
        offset=round(SR*(delay+rng.uniform(-.005,.005)))
        song[offset:,side]+=(.075*np.exp(-4.6*delay))*dry[:-offset,1-side]
song*=np.minimum(1,np.arange(len(song))[::-1,None]/(SR*.85))
song=np.tanh(song*1.47)
song*=.84/np.max(np.abs(song))
print("duration",len(song)/SR,"peak",np.abs(song).max(),"rms",np.sqrt(np.mean(song**2)))
if not np.isfinite(song).all():
    raise ArithmeticError("non-finite sample")
with Path(sys.argv[1]).open("xb") as raw, wave.open(raw,"wb") as target:
    target.setparams((2,2,SR,0,"NONE","not compressed"))
    target.writeframes((song*32767).round().astype("<i2").tobytes())
