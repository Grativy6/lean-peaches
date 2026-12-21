// Optional local check with Node, Playwright and Chrome.
const {chromium}=require('playwright')
const {pathToFileURL}=require('node:url')
const path=require('node:path')
const assert=require('node:assert/strict')

async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',req=>{if(!req.url().startsWith('file:'))errors.push(req.url())})
  page.setDefaultTimeout(4000)
  await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  assert.deepEqual(errors,[])
  const count=await page.evaluate(()=>{
   for(let i=0;i<3600;i++){
    const angle=i*Math.PI/1800
    const u=reading(Math.cos(angle),Math.sin(angle))
    const d=Math.hypot(u.b[0]-2,u.b[1]-2,u.b[2]-1)
    if(Math.abs(u.energy-10.125)>1e-11||Math.abs(u.speed-3)>1e-11||
       Math.hypot(u.momentum[0]-4.5,u.momentum[1],u.momentum[2])>1e-11||
       Math.abs(u.side-d)>1e-11||Math.abs(u.size**2-9-d*d)>1e-11)throw Error('sample '+i)
   }
   return 3600
  })
  const label=id=>page.locator('#'+id).textContent()
  for(const width of [320,390,800,1080]){
   await page.setViewportSize({width,height:880})
   for(const [id,vec] of [['hit','(2, 2, 1)'],['swap','(4.5, 0, 0)'],['back','(3.25, 1.75, −1)'],['other','(4.25, −0.25, 1)']]){
    await page.click('#'+id)
    assert.equal(await label('b'),vec)
    assert.equal(await label('energy'),'10.125 ✓')
    assert.equal(await label('speed'),'3 ✓')
    assert.equal(await label('momentum'),'(4.5, 0, 0) ✓')
    assert.equal((await label('tangent'))==='0',id==='hit')
    assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),true)
   }
   await page.focus('#angle');await page.keyboard.press('Home')
   assert.equal(await label('tangent'),'0')
   await page.keyboard.press('ArrowRight')
   assert.notEqual(await label('tangent'),'0')
   await page.locator('#ring').scrollIntoViewIfNeeded()
   const box=await page.locator('#ring').boundingBox()
   const pt=(x,y)=>[box.x+box.width*x/400,box.y+box.height*y/375]
   await page.mouse.move(...pt(56,186));await page.mouse.down()
   await page.mouse.move(...pt(84.8,99.6),{steps:6});await page.mouse.up()
   assert.equal(await label('b'),'(4.25, −0.25, 1)')
   if(process.env.SHOW_WIDTH===String(width)){
    await page.evaluate(()=>window.scrollTo(0,0))
    const image=await page.screenshot({fullPage:true,type:'jpeg',quality:80})
    console.log('SCREEN '+image.toString('base64'))
   }
  }
  assert.deepEqual(errors,[])
  console.log(count,'angles, four exact presets, keyboard and drag controls, 320/390/800/1080 px, offline.')
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
