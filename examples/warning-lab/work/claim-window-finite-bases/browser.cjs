'use strict'
const assert=require('node:assert/strict')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const dir=process.argv[3],p=await browser.newPage({offline:true,viewport:{width:1140,height:955}})
  const errors=[]
  p.on('pageerror',err=>errors.push(String(err)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await p.goto(pathToFileURL(path.resolve(process.argv[2]||'index.html')).href)
  const text=s=>p.locator(s).textContent()
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'final-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()
const tap=async s=>p.locator(s).click({timeout:3500})
 const resize=async(width,height=870)=>{await p.setViewportSize({width,height});await fit()}
 const choose=async s=>tap('[data-page="'+s+'"]')
 assert.equal(await text('#answer'),'Covered')
 await tap('#last');await tap('#reveal');assert.equal(await text('#answer'),'Missing 24')
 assert.equal(await p.locator('#spectrum span').count(),67)
 await shot('panel')
 assert.ok(await p.locator("#more").isDisabled())
 await tap('#less');assert.equal(await p.locator('#depth').inputValue(),'41')
 await tap('#more');await tap('[data-p="113"]');await tap('#inspect')
 assert.match(await text('#receipt'),/Base 113/)
 const wait=p.waitForEvent('download',{timeout:3000});await tap('#save')
 const saved=await wait;assert.equal(saved.suggestedFilename(),'Seven-meters-18-42.txt')
 const bytes=require('node:fs').readFileSync(await saved.path(),'utf8');await saved.delete()
 assert.equal(bytes,await text('#receipt')+'\n')
 await resize(320);await resize(390);await tap('#inspect');await shot('mobile');await resize(768);await resize(1140)
 console.log('PASS reveal, digit controls, meter switches, opened and downloaded readings.')
 const survey=await p.evaluate(()=>{
   const stats=[]
   const missing=[65,35,24,49,47,15,39]
   for(const [i,e] of data.entries()){
     entry=e
     const Y=2n**BigInt(e.b)
     let previous=0n
     for(let depth=1;depth<=42;depth++){
       const n=readRow(e,depth),s=count(e.k,n)
       if(n<=previous||s<=Y||s%(2n*Y)!==Y)throw Error('not a false row')
       for(const p of bases){
         const P=BigInt(p),m=P**BigInt(depth)
         if(s%m!==Y%m||(n-previous)%(m/P)!==0n)throw Error('joint')
       }
       previous=n
       active=bases[depth%bases.length]
       move(depth)
       if($('answer').textContent!=='Missing '+missing[i])throw Error('outside base')
       if($('strip').querySelectorAll('.latest').length!==1||$('strip').querySelectorAll('.y').length!==depth-1)throw Error('digits')
       const digs=[...$('strip').children].slice(0,depth).map(x=>BigInt(x.textContent))
       const P=BigInt(active)
       const read=digs.reverse().reduce((a,v)=>a*P+v,0n)
       if(read!==s%(P**BigInt(depth)))throw Error('visible digits')
     }
     stats.push([e.k,e.b,missing[i]])
   }
   return stats
 })
 console.log('PASS 294 full rows, 2058 comparisons plus prefix checks. k, b, outside digit',JSON.stringify(survey))
 await tap('#first');await tap('[data-k="14"]');await tap('#reveal');assert.equal(await text('#answer'),'Covered')
 await choose('bit');await tap('#carry');await shot('carry')
 const advanced=await p.evaluate(()=>{
   let n=0
   for(const k of [2,3,14,16,18,20,22,24,26])for(const b of [2,17,19])for(const v of [0,1,2,7]){
     $('bk').value=k;$('bp').value=b;$('bd').value=v
     for(let j=0;j<=42;j++){
       $('forward').value=j;compare()
       const [x,y]=[...$('both').querySelectorAll('.num')].map(s=>s.textContent)
       if(x!==y||!$('both').querySelector('.bad')||!$('both').querySelector('.ok'))throw Error('opposite')
       n++
     }
   }
   return n
 })
 assert.equal(advanced,4644)
 await resize(320);await p.click('#bit details summary');await fit();await resize(390);await resize(1140)
 console.log('PASS 4644 shifted readings and visible carries.')
 await choose('quiet');assert.equal(await text('#seen'),'10')
 await tap('#linear');assert.equal(await text('#seen'),'29')
 assert.match(await text('#qpower'),/818/);await shot('linear')
 const columns=await p.evaluate(()=>{
   const total=[]
   for(let i=0;i<rows.length;i++){
     const [k,p,r]=rows[i]
     const P=BigInt(p),m=P**3n
     const values=new Set(seq(p*p).map(t=>String(count(k,r+t*p)%m)))
     for(let j=0;j<p;j++){
       inspect(i,j)
       const allowed=values.has(String((2n**BigInt(r+p*(p-1)*j))%m))
       if(allowed!==$('third').children[j].classList.contains('live'))throw Error('bad gate')
     }
     total.push(values.size)
   }
   return total
 })
 assert.deepEqual(columns,[10,15,15,29,15,37])
 await resize(320);await resize(390);await resize(1140)
 await p.selectOption('#where','0');await tap('[data-h="2"]');assert.match(await text('#qpower'),/694/)
 console.log('PASS 172 exponent positions in six third-digit examples. 320, 390, 768, 1140 px. Offline.')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
