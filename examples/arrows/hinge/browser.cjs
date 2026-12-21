const assert=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const {chromium}=require("playwright"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({channel:process.env.BROWSER_CHANNEL||"chrome",headless:true});
 try{
 const page=await browser.newPage({viewport:{width:1160,height:900}});
 const bad=[];
 page.on('pageerror',e=>bad.push(e.message));page.on('request',r=>{if(!r.url().startsWith('file:'))bad.push(r.url())});
 page.setDefaultTimeout(4000);
 await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
 assert.deepEqual(bad,[]);
 const shots=async name=>{
   const f=path.join(__dirname,name+'.png');
   if(process.argv.includes('--pictures')&&!fs.existsSync(f))await page.screenshot({path:f,fullPage:true});
 };
 const check=await page.evaluate(()=>{
    function ck(x,t){if(!x)throw new Error(t)}
    const near=(v,w)=>Math.abs(v-w)<1e-8;
    ck(hits.length===332&&hits.every(({t},i)=>!i||t>hits[i-1].t+1e-9),'distinct hits');
    for(let {id,t,k} of hits){
      const A=arrows(t);
      ck(near(len(point(A,id)),sq(T))&&near(len(point(A,2047-id)),sq(T)),'sphere');
      ck(near(len(sub(point(A,id),sum(k,Tvec(t)))),0),'trace');
      let count=0;
      for(let m=0;m<=2047;m++)if(near(len(point(A,m)),sq(T)))count++;
      ck(count===2,'extra numerical hit');
    }
    for(let i=0;i<4;i++)ck(shapes[i].edges.length===[12,30,30,12][i],'edge count');
    for(let j=0;j<=72;j++){
       const A=arrows(2*pi*j/72);
       ck(A.every(v=>near(dot(v,v),L)),'arrow length');
       for(let {positions,name,i,edges} of shapes){
          const ps=masks[name].map(m=>point(A,m));
          ck(near(len(sum(...ps)),0),'center');
          ck(ps.every((v,j)=>near(len(sub(v,positions[j])),0)&&near(dot(v,v),[3*p*p,3,L,2*p*p][i])),'corner radius or position');
          ck(edges.every(([x,y])=>near(len(sub(ps[x],ps[y])),2*p)),'edge length');
       }
    }
    return masks
 });
 const log=fs.readFileSync(path.join(__dirname,'hinge.log'),'utf8');
 for(const [k,v] of Object.entries(check))assert(log.includes(k+' '+v.length+' ['+v.join(', ')+']'));
 console.log('All 46 masks and 84 edges at 73 positions, 332 distinct crossings and all 2048 groups per crossing.');
 for(const width of [1160,900,390,320]){
    await page.setViewportSize({width,height:900});
    const click=id=>page.locator('#'+id).click();
    const fits=async()=>assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth&&cvs.toDataURL().length>10000),true);
    await page.reload();if(width===1160)await shots('hinge');
    await click('all');await fits();
    if(width===1160)await shots('all-four');
    await click('single');
    for(let j=0;j<4;j++){
       await click('kind'+j);await fits();
       if(width===1160)for(let v=0;v<Object.values(check)[j].length;v++){
          await page.selectOption('#chooser',String(v));assert.equal(await page.evaluate(()=>corner),v);
       }
    }
    await click('play');await page.waitForFunction(()=>!paused&&angle>.64);await click('play');
    await click('hide');await click('find');await fits();await click('prev');
    assert.equal(await page.evaluate(()=>hit),331);
    await click('next');assert.equal(await page.evaluate(()=>hit),0);
    if(width===390)await shots('phone');
    const c=page.locator('canvas');await c.scrollIntoViewIfNeeded();const r=await c.boundingBox();
    await page.mouse.move(r.x+r.width/2,r.y+r.height/2);await page.mouse.down();await page.mouse.move(r.x+r.width/2+60,r.y+r.height/2);await page.mouse.up();assert.notEqual(await page.evaluate(()=>az),2.5);
    await click('camera');await click('single');await fits();
    console.log(width,'px. All views, swing, camera, crossing controls, no horizontal overflow.');
 }
 assert.deepEqual(bad,[]);console.log('Passed with no network access or page errors.');
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
