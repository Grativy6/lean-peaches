const {chromium}=require('playwright');
const assert=require('node:assert/strict');
const path=require('node:path');
const {pathToFileURL}=require('node:url');
(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true});
 try{
  const p=await browser.newPage({offline:true});const errors=[];
  p.on('pageerror',err=>errors.push(err.message));
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())});
  for(const width of [320,390,768,1150]){
   await p.setViewportSize({width,height:890});
   await p.goto(pathToFileURL(path.resolve(process.argv[2]||path.join(__dirname,'square.html'))).href);
   for(const n of [3,4,17]){
    await p.locator('button[data-n="'+n+'"]').click();
    assert.equal(Number(await p.locator('#n').textContent()),n);
    if(process.env.PREVIEW_DIR)await p.screenshot({path:path.join(process.env.PREVIEW_DIR,'square-'+width+'-'+n+'.png'),fullPage:true});
   }
   const values=await p.evaluate(()=>{
    const get=id=>document.getElementById(id);
    return Array.from({length:22},(_,i)=>{
      get('slots').value=i+3;get('slots').dispatchEvent(new Event('input'));
      const at=id=>parseFloat(get(id).style.left);
      return [get('loss').textContent,at('lo'),at('root'),at('hi'),document.body.scrollWidth];
    });
   });
   values.forEach(([text,lo,x,hi,w],i)=>{
    const a=2n**BigInt(i+3);
    const loss=3n*a*(a-1n)+1n;
    assert.equal(text.split(' = ')[1],String(loss));
    assert(i?lo<x&&x<hi:lo===x);
    assert(w<=width);
   });
   console.log(width,'px. Checked all 22 counts, positions and three presets.');
  }
  assert.deepEqual(errors,[]);
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
