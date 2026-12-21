// Local optional Chrome + Playwright replay. Set PREVIEW_DIR for screenshots.
const {chromium}=require('playwright')
const {pathToFileURL}=require('node:url')
const assert=require('node:assert/strict')
const path=require('node:path')
const table=require('./atlas.json')
async function main(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  page.on('pageerror',e=>errors.push(e.message))
  await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  assert.deepEqual(JSON.parse(await page.locator('#facts').textContent()),table)
  const responses=await page.evaluate(()=>{
    const results=[]
    for(let i=0;i<256;i++){
      const word=(i^(i>>1)).toString(2).padStart(8,'0')
      for(let k=0;k<8;k++){
        const b=document.getElementById('g'+k)
        if((word[k]==='1')!==(b.getAttribute('aria-pressed')==='true'))b.click()
      }
      const get=id=>document.getElementById(id)
      results.push([word,get('circuit').hidden,get('word').textContent,+get('depth').textContent])
    }
    return results
  })
  let good=0
  for(const [w,blocked,word,depth] of responses){
    const impossible=[1,2,3].some(i=>w[i]!==w[i+4])
    assert.equal(blocked,impossible)
    if(impossible)continue
    good++
    assert.equal(word,[1,4,0,2,3].map(i=>w[i]).join(''))
    assert.equal(depth,table.questions[word].depth)
  }
  assert.equal(good,32)
  let views=0
  for(const width of [1200,740,390,320]){
    await page.setViewportSize({width,height:900})
    await page.reload()
    if(process.env.PREVIEW_DIR)await page.screenshot({path:path.join(process.env.PREVIEW_DIR,width+'.png'),fullPage:true})
    const summary=await page.evaluate(()=>{
      const get=id=>document.getElementById(id)
      return Array.from(get('keys').children,button=>{
        button.click()
        const svg=get('tree'),rects=Array.from(svg.querySelectorAll('rect'),r=>r.getBoundingClientRect())
        const clash=rects.some((a,i)=>rects.slice(0,i).some(b=>
           a.left<b.right-.01&&b.left<a.right-.01&&a.top<b.bottom-.01&&b.top<a.bottom-.01))
        const full=get('circuit').hidden||document.documentElement.scrollWidth>innerWidth
        const paths=Array.from(get('stops').children,b=>{
          b.click()
          return get('route').textContent
        })
        return [button.textContent,+get('nodes').textContent,+get('depth').textContent,
                get('fixed').textContent,clash,full,paths,rects.length]
      })
    })
    for(const [k,n,d,f,clash,full,paths,len] of summary){
      const z=table.questions[k]
      assert.equal(n,[...z.forced].filter(c=>c==='1').length)
      assert.equal(d,z.depth)
      assert.equal(f,z.fixed?'Affordable':'Too expensive')
      assert.ok(!clash&&!full,[k,width,clash,full].join(' '))
      assert.equal(len,2*n+1)
      for(const [i,p] of paths.entries()){
        assert.ok(p.includes(z.paths[i]?'bits '+z.paths[i]:'no checks'))
        assert.ok(p.includes((z.fees[i]/1e6).toFixed(6)+' pJ'))
      }
      views++
    }
    await page.click('[data-preset=source]')
    assert.ok(await page.locator('#circuit').isHidden())
    await page.click('[data-preset="10110"]')
    assert.equal(await page.locator('#depth').textContent(),'3')
  }
  assert.deepEqual(errors,[])
  console.log('All 256 public questions,',views,'tree layouts and',5*views,'paid paths passed offline.')
 }finally{await browser.close()}
}
main().catch(e=>{console.error(e);process.exitCode=1})
