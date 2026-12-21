const {chromium}=require('playwright')
const path=require('node:path')
const assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const data=require('./online.json')
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const p=await browser.newPage({offline:true})
  const problems=[]
  p.on('request',r=>{if(!r.url().startsWith('file:'))problems.push(r.url())})
  p.on('pageerror',e=>problems.push(e.message))
  await p.goto(pathToFileURL(path.join(__dirname,'credit.html')).href)
  assert.deepEqual(JSON.parse(await p.locator('#facts').textContent()),data)
  let count=0
  for(const width of [1200,740,390,320]){
   await p.setViewportSize({width,height:850})
   await p.reload()
   if(process.env.PREVIEW_DIR)await p.screenshot({path:path.join(process.env.PREVIEW_DIR,'credit'+width+'.png'),fullPage:true})
   for(const [key,values] of [['flag',2],['local',1],['raw',4]]){
    await p.click('[data-mode='+key+']')
    const unique=await p.evaluate(()=>new Set(Array.from(document.querySelectorAll('.credit:not(:first-child) span:last-child'),v=>v.textContent)).size)
    assert.equal(unique,values)
   }
   const result=await p.evaluate(()=>{
    const g=id=>document.getElementById(id)
    const rows=[]
    for(let k=1;k<=17;k++)for(let r=0;r<=16;r++){
      g('states').value=k;g('peek').value=r;g('states').dispatchEvent(new Event('input'))
      const profile=[]
      for(const v of g('winner').options){
        g('winner').value=v.value
        g('winner').dispatchEvent(new Event('change'))
        profile.push(Array.from(g('line').querySelectorAll('strong'),s=>+s.textContent))
      }
      rows.push([k,r,profile,parseInt(g('total').textContent,10),document.documentElement.scrollWidth<=innerWidth])
    }
    return rows
   })
   for(const [k,r,profiles,n,ok] of result){
    const row=data.cases[k-1][r]
    assert.ok(ok);assert.equal(row.distinct,profiles.length);assert.equal(n,row.total)
    for(const seq of profiles){
      assert.equal(seq.slice(0,r).reduce((a,b)=>a+b,0),0)
      assert.equal(seq.reduce((a,b)=>a+b,0),n)
    }
    count++
   }
  }
  assert.deepEqual(problems,[])
  console.log('PASS',count,'controller views, all ties and three credit policies offline')
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
