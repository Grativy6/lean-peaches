'use strict'
// Standalone second reader of the finite data. Direct forward summation.
// With no arguments, check the saved record. --record creates it once.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const hash=require('node:crypto').createHash
const root=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const source=path.join(root,'stream.json'),save=path.join(root,'stream-verified.json')
const report=JSON.parse(fs.readFileSync(source))
const digest=f=>hash('sha256').update(fs.readFileSync(f)).digest('hex')
function reduce(z){
  if(z===0n)throw Error('zero')
  let e=0
  while(!(z&1n)){z>>=1n;e++}
  return [z,e]
}
function pop(x){
  let v=0n
  while(x){v++;x&=x-1n}
  return v
}
function direct(a,x,B){
  // Read the positive address A = 2^(B+80)-2^40+a. Work modulo
  // 2^(B+38) after clearing 2^40 in the first moment.
  const stop=BigInt(B+38),mask=(1n<<stop)-1n
  const A=(1n<<BigInt(B+80))-(1n<<40n)+BigInt(a)
  assert(x>=0n&&x<(1n<<BigInt(B))&&x%2n===0n)
  let falling=1n,old=1n,sum=0n,ones=0n
  for(let j=0n;j<stop;j++){
    // Common denominator after term j is the odd part of j!
    // times the product of the odd parts of A-i for 0 <= i <= j.
    let factor=1n
    if(j){
      const [odd,v]=reduce(j)
      factor=odd;ones+=1n-BigInt(v)
      falling=(falling*(x+1n-j))&mask
    }
    const [d,q]=reduce(A-j)
    assert(q<=40)
    const small=(BigInt(a)-j-(1n<<40n))>>BigInt(q)
    assert.equal((small-d)&mask,0n)
    const term=(falling*old)<<(40n+ones-BigInt(q))
    sum=(sum*small*factor+(j%2n?-term:term))&mask
    old=(old*small)&mask
  }
  assert.equal(sum,0n)
  assert.equal(old%2n,1n)
}
function verify(g){
  const a=g.a,B=g.through+32,x=BigInt('0x'+g.streamHex)
  assert.equal(g.start,a===394?46:41)
  assert.equal(g.through,32768)
  assert.deepEqual([g.shift14,g.shift32],
    {138:[4208,89116784],394:[12350,626077758],650:[8390,793092294]}[a])
  direct(a,x,B)
  const hist={},long=[],quick=[],side=[]
  const bank=g.controls
  for(let n=g.start;n<=g.through;n++){
    const t=n<64?g.shift14:g.shift32,L=n<64?14:32
    // Read bits in order until the first disagreement with -t.
    const bits=Number(x>>BigInt(n)&4294967295n)>>>0
    let wait=0
    while(wait<L&&((bits>>>wait)&1)===((-t>>>wait)&1))wait++
    assert(wait<L)
    wait++
    hist[wait]=(hist[wait]||0)+1
    if(wait>=11)long.push([n,wait])
    const E=n+wait
    const costParity=({138:4,394:0,650:5}[a]+E-g.start)%2
    side.push(costParity)
    if(a===650&&side.length>=6)assert.equal(new Set(side.slice(-6)).size,2)
    const c=bank.find(z=>z.n===n)
    if(c){
      const A=(1n<<BigInt(n))-(1n<<40n)+BigInt(a)
      const u=x% (1n<<BigInt(n)),z=A-1n-u
      assert.deepEqual([String(u),String(z)],c.ordinary)
      assert.equal(String((1n<<BigInt(E-1))+u),c.even)
      assert.equal(String((1n<<BigInt(E-1))+z),c.odd)
      const m=Number(pop(A-1n-u)+pop(u)-pop(A-1n))+1
      assert.equal(c.order,m+E-3)
      assert.equal(c.extra+m,E-1)
      quick.push(n)
    }
  }
  assert.deepEqual(hist,g.histogram)
  assert.deepEqual(long,g.long)
  assert.equal(quick.length,g.controls.length)
  return {a,length:B,checked:g.through-g.start+1,ordinary:quick.length,max:Math.max(...Object.keys(hist))}
}
const data=report.tables.map(g=>{const item=verify(g);console.log(item);return item})
const record={checks:data,sha256:{'stream.json':digest(source),'stream_verify.cjs':digest(__filename)}}
if(process.argv[2]==='--record')fs.writeFileSync(save,JSON.stringify(record,null,2)+'\n',{flag:'wx'})
else {assert.equal(process.argv.length,2);assert.deepEqual(record,JSON.parse(fs.readFileSync(save)))}
