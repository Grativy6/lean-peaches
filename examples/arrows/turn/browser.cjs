const assert = require('node:assert/strict');
const { chromium } = require('playwright');
const fs = require('node:fs'), path=require('node:path');
const {pathToFileURL}=require('node:url');
(async()=>{
 const browser=await chromium.launch({channel:process.env.BROWSER_CHANNEL||'chrome',headless:true});
 try{
  const page=await browser.newPage({reducedMotion:'reduce'});
  page.setDefaultTimeout(3500);
  let trouble=[];
  page.on('pageerror',e=>trouble.push(e.message));
  page.on('request',r=>{if(!r.url().startsWith('file:'))trouble.push(r.url())});
  const shot=async name=>{
    if(!process.argv.includes('--pictures'))return;
    const f=path.join(__dirname,name+'.png');
    if(!fs.existsSync(f))await page.screenshot({path:f,fullPage:true});
  };
  await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
  assert.deepEqual(trouble,[]);
  const ok=await page.evaluate(()=>{
    let errors=[];
    const ck=(b,s)=>{if(!b)errors.push(s)};
    ck(icoEdges.length===30&&middleEdges.length===24&&cubeEdges.length===12,'rings');
    for(let j=0;j<5;j++){
       const W=rot(stops[j]),v=data.angles[j];
       v.groups.forEach((g,i)=>g.forEach((t,k)=>{
        const point=v6(data.base[v.base[i][k]]),move=scale(v6(v.shifts[i]),1/30);
        ck(norm(minus(W[t],add(point,move)))<1e-9,'wrong projection');
       }));
    }
    ck([0,1,2,3,4].every((j)=>data.angles[j].groups.length===[2,7,4,4,3][j]),'stops');
    const corners=cloud('Icosahedron');
    ck(corners.every(x=>rot(stops[4]).some(y=>norm(minus(x,y))<1e-9)),'quarter turn');
    for(const [i,j] of cubeEdges)ck(mid.some(u=>norm(minus(u,scale(add(box[i],box[j]),.5)))<1e-9),'midpoint');
    loops.forEach((ids,i)=>{
      for(let j=0;j<4;j++){
       const a=mid[ids[j]], b=mid[ids[(j+1)%4]];
       ck(Math.abs(norm(minus(a,b))-2*p)<1e-9,'side');
       for(let s of [-1,1]){
         const w=scale(poles[i],s);
         ck(Math.abs(norm(minus(w,a))-2*p)<1e-9,'pole');
         for(let k=0;k<1024;k++)ck(norm(minus(vertex(k),w))>1e-6,'pole exists');
       }
      }
    });
    return errors;
  });
  assert.deepEqual(ok,[]);
  console.log('Exact data projected consistently. Shift origins, all edges, all six missing poles checked.');
  const hit=async id=>{await page.locator('#'+id).click();assert.equal(await page.locator('#'+id).getAttribute('aria-pressed'),'true')};
  const pageOK=async()=>assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth&&canvas.toDataURL().length>8000),true);
  for(const width of [1150,890,390,320]){
    await page.setViewportSize({width,height:880});
    await hit('turnTab');await hit('tilt');await hit('stop4');
    if(width===1150)await shot('turn');
    for(let j=0;j<5;j++){
       await hit('stop'+j);
       let group=page.locator('#groups button');
       assert.equal(await group.count(),1+[2,7,4,4,3][j]);
       if(width===1150){
          for(let t=1;t<await group.count();t++){
            await group.nth(t).click();
            assert.equal(await page.evaluate(()=>chosen),t-1);
          }
       }
       await pageOK();
    }
    await hit('squareTab');await hit('s0');await hit('mid');
    if(width===1150)await shot('cage');
    for(let m of ['mid','cross','pole']){
       await hit(m);
       for(let s=0;s<3;s++){await hit('s'+s);await pageOK()}
       if(width===390&&m==='pole')await shot('phone');
    }
    for(let v of ['front','top','tilt'])await hit(v);
    const stage=page.locator('#shape');await stage.scrollIntoViewIfNeeded();
    const q=await stage.boundingBox();
    let x=q.x+q.width/2,y=q.y+q.height/2;
    await page.mouse.move(x,y);await page.mouse.down();await page.mouse.move(x+56,y+13);await page.mouse.up();
    assert.equal(await page.evaluate(()=>cam===''),true);
    console.log(width,'px, five stops, square views and camera, no horizontal overflow');
  }
  await page.emulateMedia({reducedMotion:'no-preference'});
  await hit('turnTab');await hit('stop0');await page.waitForFunction(()=>!rotating&&a===stops[0]);
  assert.deepEqual(trouble,[]);
  console.log('Offline and animated controls passed.');
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
