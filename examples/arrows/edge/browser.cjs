// Run against the offline copy. Set SAVE_VIEWS=1 to keep local screenshots.
const fs=require('node:fs'), assert=require('node:assert/strict'), path=require('node:path');
const {pathToFileURL}=require('node:url');
const {chromium}=require('playwright');
const source=JSON.parse(fs.readFileSync(path.join(__dirname,'certificate.json'),'utf8'));
(async()=>{
 const b=await chromium.launch({channel:process.env.BROWSER_CHANNEL||'chrome',headless:true});
 try{
 const p=await b.newPage({offline:true,viewport:{width:1120,height:865}});
 const errors=[];
 p.on('pageerror',e=>errors.push(String(e)));
 p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())});
 await p.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
 assert.deepEqual(await p.evaluate(()=>JSON.parse(document.querySelector('#proof').textContent)),source);
 await p.locator('#level').click();
 assert.equal(await p.locator('#shadow').textContent(),'2.000');
 for(const width of [1120,768,390,320]){
   await p.setViewportSize({width,height:865});
   assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
   if(process.env.SAVE_VIEWS)await p.screenshot({path:path.join(__dirname,'view-'+width+'.png'),fullPage:true});
 }
 await p.setViewportSize({width:1120,height:865});
 assert.deepEqual(await p.evaluate(()=>extra),JSON.parse(fs.readFileSync(path.join(__dirname,'alternatives.json'),'utf8')));
 const stats=await p.evaluate(()=>{
    const info={edges:0,masks:0,sites:0};
    const assert=(t,msg)=>{if(!t)throw Error(msg)};
    const change=(i,v)=>{const e=$(i);e.value=v;e.dispatchEvent(new Event('change'))};
    const corners=new Set(),groups=new Set();
    for(const b of $('tabs').children){
      b.click();let key=b.dataset.key;
      let u=data.shapes[key];
      let pts=u.points.map(p=>real(p));
      for(const [j,edge] of u.edges.entries()){
        change('edge',j);
        const path=$('draw').querySelector('path[stroke="#ffac72"]');
        assert(Math.abs(path.getTotalLength()-124)<.001,'common ruler');
        assert(Math.abs(2-len(sub(pts[edge[0]],pts[edge[1]])))<1e-10,'true length');
        ++info.edges;
        for(let side=0;side<2;side++){
          $(side?'head':'tail').click();
          const k=edge[side],point=pts[k];
          for(const [l,mask] of u.groups[k].entries()){
            change('ways',l);
            const flat=[...$('seats').querySelectorAll('.on')].map(s=>s.textContent.charCodeAt(0)-65);
            const position=flat.map(i=>real(data.arrows[i],2)).reduce(sum,[0,0,0]);
            assert(flat.reduce((a,x)=>a+(1<<x),0)===mask,'mask');
            assert($('group').textContent===abc(mask),'letters');
            assert(len(sub(sub(position,center),point))<1e-10,'corner');
            groups.add(mask);corners.add(key+k);
          }
        }
      }
    }
    info.masks=groups.size;info.sites=corners.size;
    const visits=new Set(),other=new Set();
    const seen=new Set();
    for(let i=0;i<2;i++)for(let j=0;j<6;j++)for(let k=0;k<2;k++){
       change('alt-tetrahedron',i);change('alt-cube',j);change('alt-icosahedron',k);
       assert(fixed,'fixed view after change');
       visits.add($('version').textContent);
       const points=new Set();let edges=0;
       for(const u of Object.values(data.shapes)){
           const ps=u.points.map(p=>real(p));
           for(const [a,b] of u.edges){
              assert(Math.abs(len(sub(ps[a],ps[b]))-2)<1e-10,'distance in new drawing');edges++;
           }
           for(const [j,t] of u.points.entries()){
              points.add(JSON.stringify(t));seen.add(JSON.stringify(t));
              for(const m of u.groups[j]){
                 other.add(m);
                 const end=data.arrows.map((x,k)=>m>>k&1?real(x,2):[0,0,0]).reduce(sum,[0,0,0]);
                 assert(len(sub(sub(end,center),ps[j]))<1e-10,'other sum');
              }
           }
       }
       assert(points.size===50&&edges===90,'whole layout');
    }
    info.drawings=visits.size; info.totalMasks=other.size;info.totalSites=seen.size;
    return info;
 });
 assert.equal(stats.edges,90);assert.equal(stats.sites,50);
 assert.equal(stats.drawings,24);assert.equal(stats.totalSites,84);assert.equal(stats.totalMasks,180);
 await p.locator('#all').check();
 assert.equal(await p.locator('#draw path[stroke-opacity]').count(),4);
 await p.locator('#alt-cube').selectOption({value:'2'});
 if(process.env.SAVE_VIEWS)await p.screenshot({path:path.join(__dirname,'all-five.png'),fullPage:true});
 await p.locator('#inner').click();
 assert((await p.locator('#compare-note').textContent()).includes('shares 2 corners'));
 assert.equal(await p.locator('#all').isChecked(),false);
 if(process.env.SAVE_VIEWS)await p.screenshot({path:path.join(__dirname,'cube-three.png'),fullPage:true});
 for(let i=0;i<6;i++){
     await p.locator('#alt-cube').selectOption({value:String(i)});
     assert((await p.locator('#compare-note').textContent()).includes('shares '+(i===2?2:8)+' corners'));
 }
 await p.locator('#reset').click();
 assert.equal(await p.locator('#version').textContent(),'Drawing 1 of 24');
 await p.locator('#level').click();
 await p.locator('#yaw').evaluate(el=>{el.value='90';el.dispatchEvent(new Event('input'))});
 assert.equal(await p.locator('#shadow').textContent(),'0.000');
 await p.locator('#level').click();
 await p.locator('#collide').click();
 const val=await p.locator('#value').textContent(),a=await p.locator('#group').textContent();
 await p.locator('#ways').selectOption('1');
 assert.equal(val,await p.locator('#value').textContent());
 assert.notEqual(a,await p.locator('#group').textContent());
 const box=await p.locator('#draw').boundingBox();
 await p.mouse.move(box.x+110,box.y+110);await p.mouse.down();
 await p.mouse.move(box.x+170,box.y+110,{steps:3});await p.mouse.up();
 assert.equal(await p.locator('#shadow').textContent(),'1.000');
 assert.deepEqual(errors,[]);
 console.log('Offline page passed. Widths 320, 390, 768, 1120. Edge selection, projection, drag, six cube comparisons and repeated groups passed.',stats);
 }finally{await b.close()}
})().catch(err=>{console.error(err);process.exitCode=1});
