const {chromium}=require("playwright"),assert=require("node:assert/strict");
const path=require("node:path"),fs=require("node:fs"),{pathToFileURL}=require("node:url");
const read=f=>fs.readFileSync(path.join(__dirname,f),'utf8');
assert.ok(read('index.html').includes(read('seven.js').trim()));
const order=['octahedron','icosahedron','dodecahedron','cube','tetrahedron'];
const sizes=[[6,12,8],[12,30,20],[20,30,12],[8,12,6],[4,6,4]];
(async()=>{
 const b=await chromium.launch({channel:'chrome',headless:true});
 try{
  const p=await b.newPage({offline:true});p.setDefaultTimeout(4000);const err=[];let visited=0;
  p.on('pageerror',e=>err.push(e.message));p.on('request',r=>{if(!r.url().startsWith('file:'))err.push(r.url())});
  for(const width of [1160,390,320,810]){
   await p.setViewportSize({width,height:870});await p.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
   if(process.argv.includes('--pictures')&&[390,1160].includes(width)){
     const name=path.join(__dirname,'arrow-'+width+'.png');
     if(!fs.existsSync(name))await p.screenshot({path:name,fullPage:width<600});
   }
   for(const [i,name] of order.entries()){
    await p.click('[data-key="'+name+'"]');
    const info=await p.evaluate(()=>[document.querySelectorAll('#plot [data-index]').length,
      document.querySelectorAll('#plot path[stroke-width]').length,document.querySelectorAll('#plot polygon').length]);
    assert.deepEqual(info,sizes[i]);
    if(width===1160)for(const val of await p.locator('#pattern option').evaluateAll(ns=>ns.map(n=>n.value))){
     await p.selectOption('#pattern',val);visited++;
     const list=await p.locator('.seat.no b').allTextContents();
     assert.equal(list.join(' '),await p.locator('#pattern option:checked').textContent());
     assert.equal(list.includes('A')!==list.includes('G'),name==='octahedron');
    }
    const orig=await p.locator('#meter').innerText();assert.match(orig,/all equal/);
    await p.locator('#gain').press('Home');
    const split=await p.locator('#meter').innerText();
    assert.equal(orig!==split,i===0);
    assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),true);
    await p.click('#gold');assert.equal(await p.locator('#meter').innerText(),orig);
   }
   await p.click('[data-key="tetrahedron"]');await p.selectOption('#pattern','26');
   for(const n of ['cube','dodecahedron']){
     await p.click('[data-key="'+n+'"]');
     assert.equal(await p.locator('#pattern option:checked').innerText(),'B D E');
   }
   console.log(width,'px. All solid sizes, join and split, B D E, layout passed.');
  }
  const nn=await p.evaluate(()=>{
    let least=1e5;
    for(let a=0;a<=100;a++){
      const pts=Array.from({length:128},(_,i)=>vertices(i,a/100));
      for(const [i,j] of seven.solids.octahedron.edges)least=Math.min(least,Math.hypot(...minus(pts[i],pts[j])));
    }
    return least;
  });
  assert.ok(nn>0);
  assert.deepEqual(err,[]);assert.equal(visited,sizes.reduce((n,row)=>n+row[0],0));console.log(visited,'group selections matched. No external requests or errors.');
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
