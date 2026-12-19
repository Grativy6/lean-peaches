const {chromium}=require('playwright');
const assert=require('node:assert/strict');
const path=require('node:path');
const {pathToFileURL}=require('node:url');
(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true});
 try{
  const p=await browser.newPage({offline:true}),errors=[];
  p.on('pageerror',e=>errors.push(e.message));
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())});
  await p.goto(pathToFileURL(path.resolve(process.argv[2]||path.join(__dirname,'seam.html'))).href);
  const read=()=>p.locator('#bit').textContent();
  for(const width of [320,390,768,1160]){
   await p.setViewportSize({width,height:925});
   await p.reload();
   for(const d of [-1,0,1]){
    await p.locator('[data-d="'+d+'"]').click();
    assert.equal(await read(),d<0?'Bit 0':'Bit 1');
    assert(await p.evaluate(()=>document.body.scrollWidth<=innerWidth));
   }
   await p.click('#reverse');
   assert.equal(await read(),'Bit 0');
   await p.click('#swap');
   assert.equal(await read(),'Bit 1');
   assert.equal(await p.locator('#exit').textContent(),'Exit 211°');
   await p.locator('#heading').press('ArrowLeft');
   assert.equal(await p.locator('#exit').textContent(),'Exit 210°');
   if(process.env.PREVIEW_DIR)await p.screenshot({path:path.join(process.env.PREVIEW_DIR,'ring-'+width+'.png'),fullPage:true});
  }
  const count=await p.evaluate(()=>{
    let tests=0;
    const get=id=>document.getElementById(id);
    for(let s=0;s<=360;s++){
      get('seam').value=s;
      const flags=[];
      for(let h=0;h<360;h++){
        get('heading').value=h;
        get('heading').dispatchEvent(new Event('input'));
        const v=Number(get('bit').textContent.slice(-1));
        if(get('exit').textContent!=='Exit '+h+'°')throw Error('Wrong exit');
        if(h>=180&&flags[h-180]===v)throw Error('Equal opposite labels');
        flags.push(v);tests++;
      }
      const jumps=flags.map((v,i)=>flags[(i+359)%360]===v?-1:i).filter(i=>i>=0);
      if(jumps.length!==2||jumps[0]!==s%180||jumps[1]!==s%180+180)throw Error('Wrong seam');
    }
    return tests;
  });
  assert.equal(count,361*360);
  assert.deepEqual(errors,[]);
  console.log(count,'sampled pairs. Correct exits, opposite labels, exactly the specified jumps. Four browser widths passed.');
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
