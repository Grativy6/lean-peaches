// Offline regression for the two drawings. Run from this directory.
const {chromium}=require("playwright"),assert=require("node:assert/strict");
const path=require("node:path"),fs=require("node:fs"),{pathToFileURL}=require("node:url");
(async()=>{
 const b=await chromium.launch({channel:"chrome",headless:true});
 try {
  const p=await b.newPage({offline:true});p.setDefaultTimeout(3500);
  const err=[];p.on('pageerror',e=>err.push(e.message));p.on('request',r=>{if(!r.url().startsWith('file:'))err.push(r.url())});
  await p.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
  const n=await p.evaluate(()=>{
    const near=(x,y)=>Math.abs(x-y)<1e-9;
    let count=0;
    for(const q of [false,true]){
      const arr=q?v4:v3;
      for(const v of arr)if(!near(dot(v,v),L))throw Error("Unequal arrows");
      for(const [s,ids] of Object.entries(masks)){
        const pts=ids.map(m=>point(m,q));
        const degree={Octahedron:4,Icosahedron:5,Dodecahedron:3,Cube:3,Tetrahedron:3}[s];
        if(!ids.every(x=>shiftMask(x,q)>0&&shiftMask(x,q)<2**arr.length))throw Error('Mask');
        for(const v of pts){
          const ds=pts.filter(w=>w!==v).map(w=>distance(v,w));
          const d=Math.min(...ds);
          if(!(d>1e-8)||ds.filter(x=>near(x,d)).length!==degree)throw Error('Neighborhood');
          if(s===oct&&!near(d,Math.sqrt(8)))throw Error('Octahedron');
          count++;
        }
      }
    }
    for(let i=0;i<=100;i++){
      $('rotate').value=i;redraw();
      let j=+$('tilt').dataset.join;
      let actual=8-height**2*Math.sin((1-i/100)*theta)**2;
      if(!near(j*j,actual))throw Error('Wrong edge '+i);
    }
    return count;
  });
  assert.equal(n,100); // 4+8+6+12+20 = 50 per world
  console.log(n,'displayed vertices, all lengths and neighbors, 101 angles passed.');
  for(const width of [320,390,768,1140]){
   await p.setViewportSize({width,height:845});
   await p.click('#hide');
   for(const [i,q] of [6,12,20,8,4].entries()){
     await p.locator('#tabs button').nth(i).click();
     assert.equal(await p.locator('#corner option').count(),q);
     await p.selectOption('#corner',String(q-1));
     for(const id of ['flat','tilt'])assert.equal(await p.locator('#'+id+' [data-id]').count(),q);
     assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),true);
   }
   await p.click('#half');await p.click('#show');
   assert.ok(Math.abs(+await p.getAttribute('#tilt','data-join')-Math.sqrt(8))<1e-9);
   await p.click('#hide');assert.ok(+await p.getAttribute('#tilt','data-join')<2.11);
   const dest=path.join(__dirname,'view-'+width+'.png');
   if(process.argv.includes('--pictures')&&[390,1140].includes(width)&&!fs.existsSync(dest))
      await p.screenshot({path:dest,fullPage:true});
   console.log(width,'px. Size, selection, hidden and true views passed.');
  }
  assert.deepEqual(err,[]); console.log('No page errors or external requests.');
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
