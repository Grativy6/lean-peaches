const assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path');
const { pathToFileURL } = require('node:url');
const { chromium } = require('playwright');
(async () => {
 const browser = await chromium.launch({channel:process.env.BROWSER_CHANNEL || 'chrome', headless:true});
 try{
  const page = await browser.newPage({viewport:{width:1160,height:950}});
  const problems=[];
  page.on('pageerror',e=>problems.push(e.message));
  page.on('request',r=>{if(!r.url().startsWith('file:')) problems.push(r.url())});
  await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
  const shot=async(name)=>{
     if(!process.argv.includes('--pictures'))return;
     const f=path.join(__dirname,name+'.png');
     if(!fs.existsSync(f))await page.screenshot({path:f,fullPage:true});
  };
  await shot('pentagon');
  const result=await page.evaluate(()=>{
    const close=(a,b)=>Math.abs(a-b)<1e-11;
    let bad=[];
    for(let data of [cap,square])for(let [i,x] of data.entries()){
       if(!close(len(x)**2,3*p*p))bad.push('radius');
       if(data===cap&&!close(x[1]-p*x[2],2*p-1))bad.push('plane');
       for(let j=i+1;j<data.length;j++){
         const dsq=x.reduce((u,z,k)=>u+(z-data[j][k])**2,0);
         const adjacent=j-i===1||j-i===data.length-1;
         if(!close(dsq,adjacent?4*p*p:(data===cap?4:8*p*p)))bad.push('chord');
         if(!close(Math.abs(dot(x,data[j])),data===square||adjacent?p*p:Math.sqrt(5)*p*p))bad.push('angle');
       }
    }
    return bad;
  });
  assert.deepEqual(result,[]);
  const click=s=>page.locator(s).click({timeout:2500});
  for(const width of [1160,820,390,320]){
    await page.setViewportSize({width,height:920});
    for(const [mode,n,good] of [['#five',5,2],['#four',4,3]]){
       await click(mode);
       assert.equal(await page.locator('.pairs button').count(),n-1);
       assert.equal(await page.locator('.pairs button.good').count(),good);
       for(let j=1;j<n;++j){
          await click('[data-i="'+j+'"]');
          assert.equal(await page.locator('.pairs button[aria-pressed=true]').getAttribute('data-i'),String(j));
          assert.equal((await page.locator('#comparison').innerText()).includes('miss.'),n===5&&(j===2||j===3));
       }
       await click('[data-i="2"]');
       for(let [id,a] of [['face',0],['edge',90],['turn',32]]){
          await click('#'+id);
          assert.equal(await page.locator('#tilt').inputValue(),String(a));
          assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false);
          assert.ok(await page.evaluate(()=>document.querySelector('canvas').toDataURL().length>10000));
          if(width===390&&n===5&&id==='face')await shot('phone');
          if(width===1160&&n===4&&id==='turn')await shot('cube');
       }
       await page.locator('canvas').scrollIntoViewIfNeeded();
       const box=await page.locator('canvas').boundingBox();
       const x=box.x+box.width/2, y=box.y+box.height/2;
       await page.mouse.move(x,y);await page.mouse.down();await page.mouse.move(x+50,y+30);await page.mouse.up();
       assert.notEqual(await page.locator('#tilt').inputValue(),'32');
       await click('#turn');
    }
    console.log(width,'px. Both shapes, pairs, three views, drag, no horizontal overflow.');
  }
  assert.deepEqual(problems,[]);
  console.log('All coordinates, chord lengths, absolute angles and the common plane passed. Offline only.');
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
