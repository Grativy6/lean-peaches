'use strict'
const assert=require('node:assert/strict')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
;(async()=>{
  const browser=await chromium.launch({channel:'chrome',headless:true})
  try{
    const p=await browser.newPage({offline:true})
    const errors=[]
    p.on('pageerror',err=>errors.push(String(err)))
    p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
    await p.goto(pathToFileURL(path.join(__dirname,'..','index.html')).href)
    await p.locator('a[href="fixed-lamps/index.html"]').click()
    const get=id=>p.locator('#'+id).textContent()
    const act=id=>p.locator('#'+id).click()
    for(const width of [1140,390,320]){
      await p.setViewportSize({width,height:870})
      for(const [sites,first,next] of [[4,4,3],[17,6,6],[35,7,7],[36,8,7],[42,8,7],[64,8,7]]){
        await p.getByRole('button',{name:String(sites),exact:true}).click()
        assert.match(await get('fixed'),new RegExp('^'+first+' lamps'))
        assert.match(await get('adapt'),new RegExp('^'+next+' lamps'))
        assert.match(await get('verdict'),/one site/)
        const addr=await get('atext')
        await act('two')
        assert.match(await get('verdict'),/more than one/)
        assert.equal(addr.split('?')[0],(await get('atext')).split('?')[0])
        assert.notEqual(addr,await get('atext'))
        assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
        if(sites===42&&process.argv[2])await p.screenshot({path:path.join(process.argv[2],'lamps-'+width+'.png'),fullPage:true})
        await act('clear')
        assert.match(await get('verdict'),/empty/)
        await act('one')
      }
    }
    await p.locator('a[href="../index.html"]').click()
    assert.ok(await p.locator('a[href="fixed-lamps/index.html"]').count())
    assert.deepEqual(errors,[])
    console.log('PASS six panel sizes, single, double and empty rooms, three widths, forward and return links')
  } finally {await browser.close()}
})().catch(error=>{console.error(error);process.exitCode=1})
