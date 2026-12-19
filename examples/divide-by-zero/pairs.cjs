// Check the interactive six-cube with a separate enumeration of all flip orders.
const assert=require('node:assert/strict');
const {chromium}=require('playwright');
const {pathToFileURL}=require('node:url');
const path=require('node:path');
const url=pathToFileURL(path.resolve(process.argv[2]||path.join(__dirname,'cube.html'))).href;
function* orders(arr){
  if(arr.length===0){yield [];return}
  for(const a of arr)for(const tail of orders(arr.filter(b=>b!==a)))yield [a,...tail];
}
const binary=i=>i.toString(2).padStart(6,'0');
function report(n){
  const a=binary(n);
  return [0,1,2].map(i=>Math.max(a[i],a[i+3])).join('');
}
const keep=new Set(),all=[];
for(const order of orders([1,2,4,8,16,32])){
  const path=[42];
  for(const mask of order)path.push(path.at(-1)^mask);
  assert.equal(path.at(-1),21);all.push(path);
  if(path.every(n=>report(n)==='111'))keep.add(path.join(','));
}
assert.equal(all.length,720);assert.equal(keep.size,90);
async function run(){
  const b=await chromium.launch({headless:true,channel:'chrome'});
  try{
    const p=await b.newPage({offline:true,reducedMotion:'reduce'});
    const errors=[];
    p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())});
    p.on('pageerror',e=>errors.push(e.message));p.setDefaultTimeout(4500);
    const press=id=>p.locator('#'+id).click();
    const label=id=>p.locator('#'+id).textContent();
    const fit=async()=>assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    for(const width of [320,390,551,768,851,960,1280]){
      await p.setViewportSize({width,height:890});
      await p.goto('about:blank');await p.goto(url+'#six');
      assert.equal(await label('number6'),'Pair 42');
      for(const full of [true,false]){
        if(!full)await press('only27');
        const cards=await p.evaluate(()=>{
          const id=s=>document.getElementById(s);
          return [...document.querySelectorAll('.point:not([hidden])')].map(btn=>{
            btn.click();
            const {x,y,width,height}=btn.getBoundingClientRect();
            btn.scrollIntoView({block:'center'});
            const r=btn.getBoundingClientRect();
            return [Number(btn.dataset.address),id('number6').innerText,id('union').textContent,
              [...document.querySelectorAll('.point.near:not([hidden])')].map(o=>+o.dataset.address),
              [...document.querySelectorAll('.sixbits button:enabled')].map(o=>+o.dataset.mask),
              document.elementFromPoint(r.x+width/2,r.y+height/2)===btn,
              id('sixProof').textContent, id('sixReport').textContent,document.body.scrollWidth];
          });
        });
        const records=await p.evaluate(()=>JSON.parse(document.getElementById('evidence').textContent));
        assert.equal(cards.length,full?64:27);
        let degree=0;
        for(const [n,title,mask,around,buttons,hit,proof,log,w] of cards){
          assert(hit,'Obscured '+n+' at '+width);assert(w<=width);
          assert.equal(title,'Pair '+n);assert.equal(mask,report(n));
          const neighbours=cards.filter(([m])=>[...binary(m)].filter((bit,i)=>bit!==binary(n)[i]).length===1).map(([m])=>m);
          assert.deepEqual(around,neighbours);
          assert.deepEqual(buttons.map(i=>i^n).sort((a,b)=>a-b),neighbours);
          assert.equal(proof,records.pairs[n].proof);assert.equal(log,records.pairs[n].report);
          degree+=around.length;
        }
        assert.equal(degree/2,full?192:54);
        await fit();
      }
      if(width===1280){
        const shown=await p.evaluate(()=>Array.from({length:90},()=>{
          const route=[...document.querySelectorAll('[data-stop]')].map(b=>b.dataset.stop).join(',');
          document.getElementById('otherWay').click();return route;
        }));
        assert.equal(shown.length,90);assert.deepEqual(new Set(shown),keep);
      }
      await press('safeWay');
      for(const n of [42,58,62,63,31,29,21]){
        await p.locator('[data-stop="'+n+'"]').click();
        assert.equal(await label('number6'),'Pair '+n);assert.equal(await label('union'),'111');
      }
      await press('zeroWay');
      await p.locator('[data-stop="0"]').click();
      assert.equal(await label('union'),'000');
      await p.locator('[data-mask="32"]').click();
      assert.equal(await label('number6'),'Pair 32');
      await press('seePair');assert.equal(await label('pairnum'),'32');
      await press('showSix');assert.equal(await label('number6'),'Pair 32');
      await press('fly');await press('refund');await press('openAppeal');
      for(const d of [0,1,16,17,18,999]){
        await p.locator('[data-divisor="'+d+'"]').click();
        const q=d?Math.floor(17/d):0;
        assert((await label('slip')).startsWith('('+q+', '+(17-d*q)+')'));
        await fit();
      }
      console.log(width,'px, 64 + 27 vertices, 192 + 54 edges, both routes, proof link and six receipts passed.');
    }
    assert.deepEqual(errors,[]);console.log('720 flip orders, all 90 preserving walks matched. No external requests.');
  }finally{await b.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1});
